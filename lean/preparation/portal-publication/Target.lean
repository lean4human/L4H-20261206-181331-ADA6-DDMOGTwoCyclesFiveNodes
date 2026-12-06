import Mathlib

/-!
Definitions adapted from the trureturing DDMOG development, Apache-2.0.
Source revision: 2669ea7fe350f815b9d84bfff3eb4e33f3a22f6a.
-/

open Finset

open Classical in
noncomputable def TwoCycles.weight {V : Type} [Fintype V] (D : Digraph V)
    (label : V → ℤ) (vertex : V) : ℤ :=
  (∑ v, if D.Adj v vertex then label v else 0) -
    (∑ v, if D.Adj vertex v then label v else 0)

def TwoCycles.IsDDMLabeling {V : Type} [Fintype V] (D : Digraph V) (label : V → ℤ) : Prop :=
  Set.BijOn label Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℕ, ∀ v, TwoCycles.weight D label v = (k : ℤ)

noncomputable def TwoCycles.weightedJoin {V W : Type} [Fintype W] (G : Digraph V)
    (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => TwoCycles.weight H h x = -g v
    | .inr x, .inl v => TwoCycles.weight H h x = g v

open Classical in
noncomputable def TwoCycles.attachmentNodes {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Finset V :=
  univ.filter fun v => ∃ x,
    (TwoCycles.weightedJoin G g H h).Adj (.inl v) (.inr x) ∨
    (TwoCycles.weightedJoin G g H h).Adj (.inr x) (.inl v)

def TwoCycles.UnshiftedAttachment {V W : Type} [Fintype V] [Fintype W]
    (s : ℕ) (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
    (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
  (∀ x, TwoCycles.weight H h x = 0 ∨ ∃ v, |TwoCycles.weight H h x| = g v) ∧
  Std.Asymm (TwoCycles.weightedJoin G g H h).Adj ∧
  TwoCycles.IsDDMLabeling (TwoCycles.weightedJoin G g H h) (Sum.elim g h) ∧
  (TwoCycles.attachmentNodes G g H h).card = s

def TwoCycles.cycles (p L : ℕ) [NeZero L] : Digraph (Fin p × Fin L) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

def TwoCycles.fiveNodeLengths (p : ℕ) : Set ℕ :=
  { L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ) (h : Fin p × Fin L → ℤ),
      Std.Asymm G.Adj ∧ TwoCycles.IsDDMLabeling G g ∧
        TwoCycles.UnshiftedAttachment 5 G g (TwoCycles.cycles p L) h }

def wishpool_target_prop : Prop :=
  IsLeast (TwoCycles.fiveNodeLengths 2) 10
