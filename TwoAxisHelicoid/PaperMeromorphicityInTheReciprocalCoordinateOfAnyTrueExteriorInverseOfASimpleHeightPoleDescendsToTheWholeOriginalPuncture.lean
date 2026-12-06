import TwoAxisHelicoid.PaperReciprocalHeightInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Bornology
/-- A local inverse at infinity need not be given its value at infinity.
Meromorphic extension in its reciprocal variable descends through the true
simple-height coordinate without prescribing any point values at the origin. -/
theorem meromorphic_extension_in_the_reciprocal_coordinate_of_any_genuine_inverse_of_a_simple_height_pole_descends_to_the_original_puncture
    {J H K : ℂ→ℂ} (mer : MeromorphicAt H 0) (ord : meromorphicOrderAt H 0=(-1:ℤ))
    (left : ∀ᶠ z in 𝓝[≠] (0:ℂ), K (H z)=z)
    (ext : MeromorphicAt (fun t:ℂ=>J (K t⁻¹)) 0) : MeromorphicAt J 0 := by
  obtain ⟨f,_,af,_,f0,_,_,_,power⟩:=meromorphic_pole_power_coordinate mer (n:=1) (by decide) (by simpa using ord)
  have m : MeromorphicAt (fun t:ℂ=>J (K t⁻¹)) (f 0) := f0.symm ▸ ext
  apply (m.comp_analyticAt af).congr
  filter_upwards [power,left] with z h a
  change J (K (f z)⁻¹)=J z
  simpa only [pow_one] using congrArg J ((congrArg K h).symm.trans a)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphic_extension_in_the_reciprocal_coordinate_of_any_genuine_inverse_of_a_simple_height_pole_descends_to_the_original_puncture
