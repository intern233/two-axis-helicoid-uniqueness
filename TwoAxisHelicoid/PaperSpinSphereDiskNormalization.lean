import TwoAxisHelicoid.PaperSpinOrientedDiskMatching
import TwoAxisHelicoid.PaperSpinCenteredSphereDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)

def spinComplexScale (r:ℂ) (n:r≠0):ℂ≃ₘ^ω⟮Cp,Cp⟯ℂ where
  toFun z:=z*r
  invFun z:=z/r
  left_inv z:=mul_div_cancel_right₀ z n
  right_inv z:=div_mul_cancel₀ z n
  contMDiff_toFun:=(contDiff_id.mul contDiff_const).contMDiff
  contMDiff_invFun:=(contDiff_id.div_const r).contMDiff

def spinRoundParameter (r:ℝ) (rp:0<r):PartialDiffeomorph Cp Cp SpinRiemannSphere ℂ ω:=
  (spinMaximalAnalyticChart SpinRiemannSphere.plane SpinRiemannSphere.plane_maximal).trans
    (spinComplexScale (r:ℂ) (Complex.ofReal_ne_zero.mpr rp.ne')).toPartialDiffeomorph

def spinRoundParamDisk (r R:ℝ) (rp:0<r) (op:0<R):SpinParamDisk SpinRiemannSphere:=
  .ofHolomorphic (spinRoundParameter r rp) (r:=R) op (fun _ _=>⟨mem_univ _,mem_univ _⟩)

theorem spinRoundParamDisk_read (r R:ℝ) (rp:0<r) (op:0<R) (z:ℂ):
    (spinRoundParamDisk r R rp op).chart.symm z=SpinRiemannSphere.finite (z/(r:ℂ)):=rfl

theorem SpinParamDisk.normalize_on_sphere (C:SpinParamDisk SpinRiemannSphere) {r:ℝ} (rp:0<r) (room:r<C.radius):
    ∃ (N:SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere) (b:ℝ),r<b ∧ b<C.radius ∧
      (∀p,0<LinearMap.det (mfderiv Rp Rp N p).toLinearMap) ∧
      ∀z:ℂ,‖z‖≤b→N (C.chart.symm z)=SpinRiemannSphere.finite (z/(r:ℂ)):=by
  let D:=spinRoundParamDisk r C.radius rp C.radius_pos
  obtain ⟨N,_,b,_,_,positive,margin,eq,_,_⟩:=spin_oriented_disk_matching univ isOpen_univ isPreconnected_univ
    (fun _:Unit=>C) (fun _:Unit=>D) (fun _=>r) (fun _=>rp) (fun _=>room) (fun _=>room)
    (fun _=>subset_univ _) (fun _=>subset_univ _) (fun i j ne=>False.elim (ne (Subsingleton.elim i j)))
    (fun i j ne=>False.elim (ne (Subsingleton.elim i j)))
  exact ⟨N,b (), (margin ()).1,(margin ()).2.1,positive,fun z hz=>eq () z hz⟩

theorem SpinParamDisk.normalize_boundary {C:SpinParamDisk SpinRiemannSphere} {r b:ℝ} (rp:0<r) (room:r≤b)
    (N:SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere)
    (act:∀z:ℂ,‖z‖≤b→N (C.chart.symm z)=SpinRiemannSphere.finite (z/(r:ℂ))):
    N '' (C.chart.symm '' sphere 0 r)=SpinRiemannSphere.finite '' sphere (0:ℂ) 1:=by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have n:‖z‖=r:=by simpa only [mem_sphere,dist_zero_right] using hz
    have new:z/(r:ℂ)∈sphere 0 1:=by rw [mem_sphere,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le,n,div_self rp.ne']
    exact ⟨_,new,(act z (n ▸ room)).symm⟩
  · rintro ⟨z,hz,rfl⟩
    have n:‖z‖=1:=by simpa only [mem_sphere,dist_zero_right] using hz
    have nR:‖z*(r:ℂ)‖=r:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le,n,one_mul]
    refine ⟨_,⟨z*(r:ℂ),by simpa only [mem_sphere,dist_zero_right] using nR,rfl⟩,?_⟩
    exact (act _ (nR.le.trans room)).trans (congrArg SpinRiemannSphere.finite (mul_div_cancel_right₀ z (Complex.ofReal_ne_zero.mpr rp.ne')))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.normalize_on_sphere
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.normalize_boundary
