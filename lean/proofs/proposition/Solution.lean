-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.FiniteGroups.Gauss.TarnauceanuImage

private theorem tarnauceanuGaussImage_eq :
    tarnauceanuGaussImage = D5.S3.FiniteGroups.Gauss.TarnauceanuImage.gaussImage := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨G, groupG, finiteG, h⟩
    exact ⟨⟨G, groupG, finiteG⟩, Subtype.ext h⟩
  · rintro ⟨G, h⟩
    exact ⟨G.Carrier, G.group, G.finite, congrArg Subtype.val h⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [tarnauceanuGaussImage_eq]
  exact D5.S3.FiniteGroups.Gauss.TarnauceanuImage.image_not_closed_and_discrete
