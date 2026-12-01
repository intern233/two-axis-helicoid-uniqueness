/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Sobolev.Euclidean.WeakDerivative.Basic

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem HasWeakPartialDeriv.finset_sum
    {i : Fin d} {Omega : Set E} {ι : Type*} (s : Finset ι)
    {f g : ι → E → ℝ}
    (hf : ∀ j ∈ s, LocallyIntegrable (f j) (volume.restrict Omega))
    (hg : ∀ j ∈ s, LocallyIntegrable (g j) (volume.restrict Omega))
    (hparts : ∀ j ∈ s, HasWeakPartialDeriv i (g j) (f j) Omega) :
    HasWeakPartialDeriv i (fun x => ∑ j ∈ s, g j x)
      (fun x => ∑ j ∈ s, f j x) Omega := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro phi hphi hphi_cpt hphi_sub
      simp
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hparts j (Finset.mem_insert_self _ _)).add
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
          (fun k hk => hg k (Finset.mem_insert_of_mem hk))
          (fun k hk => hparts k (Finset.mem_insert_of_mem hk)))
        (hf j (Finset.mem_insert_self _ _))
        (locallyIntegrable_finsetSum s (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
        (hg j (Finset.mem_insert_self _ _))
        (locallyIntegrable_finsetSum s (fun k hk => hg k (Finset.mem_insert_of_mem hk)))

end DeGiorgi
