import Mathlib

/-- Tărnăuceanu's invariant, summed over the actual subgroups of a finite group. -/
noncomputable def tarnauceanuGaussValue (G : Type) [Group G] : ℝ :=
  (∑ᶠ H : Subgroup G, (Nat.card (MulAut H) : ℝ)) / (Nat.card G : ℝ)

/-- The image over finite groups, considered in the real subspace `[1, ∞)`. -/
def tarnauceanuGaussImage : Set (Set.Ici (1 : ℝ)) :=
  {x | ∃ (G : Type) (groupG : Group G),
    Finite G ∧ @tarnauceanuGaussValue G groupG = x.val}

/-- Tărnăuceanu, Remark 3.4. Is the Gauss image closed and discrete? -/
def wishpool_target_prop : Prop :=
  IsClosed tarnauceanuGaussImage ∧ DiscreteTopology tarnauceanuGaussImage
