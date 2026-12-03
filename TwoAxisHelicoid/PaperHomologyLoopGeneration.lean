import TwoAxisHelicoid.PaperTorusSingularStraightEdges
import TwoAxisHelicoid.PaperGeometricLoopHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath

/-! Actual mod-two singular homology in degree one from paths and their homotopies. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial unitInterval
variable {X : Type} [TopologicalSpace X] {x y z : X}

def generalPathEdgeClass (p : Path x y) : (geometricSingularComplex X).opcycles 1 :=
  singularEdgeClass (p.toContinuousMap.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩)

private def parameterPathMap (p : Path x y) : C(ℂ,X) :=
  p.extend.comp ⟨Complex.re,Complex.continuous_re⟩

private theorem realAffineEdge_re (a b : ℝ) (s : StdSimplex ℝ (Fin 2)) :
    (affineSingularEdge (a : ℂ) (b : ℂ) s).re =
      (1-(StdSimplex.homeomorphI s).1)*a + (StdSimplex.homeomorphI s).1*b := by
  rw [affineSingularEdge_apply_weights,StdSimplex.homeomorphI_apply_coe]
  have hs := s.total_fin_two
  simp only [add_re,real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  rw [show s.weights 0 = 1 - s.weights 1 by linarith]

private theorem pathEdge_eq_projected (p : Path x y) :
    generalPathEdgeClass p = projectedAffineEdgeClass (parameterPathMap p) 0 1 := by
  apply congrArg singularEdgeClass
  ext s
  change p (StdSimplex.homeomorphI s) = p.extend (affineSingularEdge 0 1 s).re
  have h := realAffineEdge_re 0 1 s
  simp only [Complex.ofReal_zero,Complex.ofReal_one,mul_zero,mul_one,zero_add] at h
  rw [h,Path.extend_apply _ (StdSimplex.homeomorphI s).2]

theorem generalPathEdgeClass_trans (p : Path x y) (q : Path y z) :
    generalPathEdgeClass (p.trans q) = generalPathEdgeClass p + generalPathEdgeClass q := by
  let f := parameterPathMap (p.trans q)
  let m : ℂ := ((1/2:ℝ):ℂ)
  have hl : projectedAffineEdgeClass f 0 m = generalPathEdgeClass p := by
    apply congrArg singularEdgeClass
    ext s
    let t := StdSimplex.homeomorphI s
    change (p.trans q).extend (affineSingularEdge 0 m s).re = p t
    have h := realAffineEdge_re 0 (1/2:ℝ) s
    change (affineSingularEdge 0 m s).re = (1-t.1)*0+t.1*(1/2) at h
    rw [h,mul_zero,zero_add,Path.extend_trans_of_le_half _ _ (by linarith [t.2.2])]
    rw [show 2*(t.1*(1/2))=t.1 by ring,Path.extend_apply _ t.2]
  have hr : projectedAffineEdgeClass f m 1 = generalPathEdgeClass q := by
    apply congrArg singularEdgeClass
    ext s
    let t := StdSimplex.homeomorphI s
    change (p.trans q).extend (affineSingularEdge m 1 s).re = q t
    have h := realAffineEdge_re (1/2:ℝ) 1 s
    change (affineSingularEdge m 1 s).re = (1-t.1)*(1/2)+t.1*1 at h
    rw [h,mul_one,Path.extend_trans_of_half_le _ _ (by linarith [t.2.1])]
    rw [show 2*((1-t.1)*(1/2)+t.1)-1=t.1 by ring,Path.extend_apply _ t.2]
  exact (pathEdge_eq_projected _).trans ((projectedAffineEdgeClass_add f 0 m 1).trans (congrArg₂ (·+·) hl hr))

theorem generalPathEdgeClass_refl (x : X) : generalPathEdgeClass (Path.refl x) = 0 := by
  have h := generalPathEdgeClass_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact add_left_cancel (by simpa using h.symm : generalPathEdgeClass (Path.refl x) +
    generalPathEdgeClass (Path.refl x) = generalPathEdgeClass (Path.refl x) + 0)


private theorem affEdge_re_im (a b : ℂ) (s : StdSimplex ℝ (Fin 2)) :
    (affineSingularEdge a b s).re =
      (1-(StdSimplex.homeomorphI s).1)*a.re+(StdSimplex.homeomorphI s).1*b.re ∧
    (affineSingularEdge a b s).im =
      (1-(StdSimplex.homeomorphI s).1)*a.im+(StdSimplex.homeomorphI s).1*b.im := by
  rw [affineSingularEdge_apply_weights,StdSimplex.homeomorphI_apply_coe]
  have h0 : s.weights 0 = 1 - s.weights 1 := by linarith [s.total_fin_two]
  simp only [h0,Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero, true_and]

/-- A true path homotopy relative to endpoints gives equality in the singular two-boundary
quotient. Its square is evaluated on two affine triangles. -/
theorem generalPathEdgeClass_homotopic {p q : Path x y} (hom : p.Homotopic q) :
    generalPathEdgeClass p = generalPathEdgeClass q := by
  obtain ⟨H⟩ := hom
  let cl := Set.projIcc (0 : ℝ) 1 zero_le_one
  let F : C(ℂ,X) := ⟨fun z => H (cl z.im,cl z.re), H.continuous.comp
    ((continuous_projIcc.comp Complex.continuous_im).prodMk (continuous_projIcc.comp Complex.continuous_re))⟩
  have hcl (s : I) : cl s.1 = s := Set.projIcc_of_mem zero_le_one s.2
  have B : projectedAffineEdgeClass F 0 1 = generalPathEdgeClass p := by
    apply congrArg singularEdgeClass
    ext s
    have h := affEdge_re_im 0 1 s
    simp only [Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,mul_one,mul_zero,
      zero_add,add_zero] at h
    change H (cl _,cl _) = p (StdSimplex.homeomorphI s)
    rw [h.1,h.2,hcl (StdSimplex.homeomorphI s),show cl 0 = 0 from hcl 0]
    exact H.apply_zero _
  have T : projectedAffineEdgeClass F Complex.I (1+Complex.I) = generalPathEdgeClass q := by
    apply congrArg singularEdgeClass
    ext s
    have h := affEdge_re_im Complex.I (1+Complex.I) s
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.I_re,
      Complex.I_im,mul_one,mul_zero,zero_add,add_zero,sub_add_cancel] at h
    change H (cl _,cl _) = q (StdSimplex.homeomorphI s)
    rw [h.1,h.2,hcl (StdSimplex.homeomorphI s),show cl 1 = 1 from hcl 1]
    exact H.apply_one _
  have L : projectedAffineEdgeClass F 0 Complex.I = generalPathEdgeClass (Path.refl x) := by
    apply congrArg singularEdgeClass
    ext s
    have h := (affEdge_re_im 0 Complex.I s).1
    simp only [Complex.zero_re,Complex.I_re,mul_zero,add_zero] at h
    change H (cl _,cl _) = x
    rw [h,show cl 0 = 0 from hcl 0]
    exact H.source _
  have R : projectedAffineEdgeClass F 1 (1+Complex.I) = generalPathEdgeClass (Path.refl y) := by
    apply congrArg singularEdgeClass
    ext s
    have h := (affEdge_re_im 1 (1+Complex.I) s).1
    simp only [Complex.add_re,Complex.one_re,Complex.I_re,add_zero,mul_one,sub_add_cancel] at h
    change H (cl _,cl _) = y
    rw [h,show cl 1 = 1 from hcl 1]
    exact H.target _
  have rect := (projectedAffineEdgeClass_add F 0 1 (1+Complex.I)).symm.trans
    (projectedAffineEdgeClass_add F 0 Complex.I (1+Complex.I))
  simpa only [B,T,L,R,generalPathEdgeClass_refl,zero_add,add_zero] using rect

theorem generalPathEdgeClass_symm (p : Path x y) :
    generalPathEdgeClass p.symm = -generalPathEdgeClass p := by
  have h := generalPathEdgeClass_homotopic (Path.Homotopic.trans_symm p)
  rw [generalPathEdgeClass_trans,generalPathEdgeClass_refl] at h
  exact eq_neg_of_add_eq_zero_right h

theorem generalLoopClass_opcycles (p : Path x x) :
    (geometricSingularComplex X).homologyι 1 (geometricLoopHomologyClass p) =
      generalPathEdgeClass p := geometricLoopHomologyClass_opcycles p

theorem generalLoopClass_trans (p q : Path x x) :
    geometricLoopHomologyClass (p.trans q) = geometricLoopHomologyClass p +
      geometricLoopHomologyClass q := by
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [map_add,generalLoopClass_opcycles,generalLoopClass_opcycles,generalLoopClass_opcycles,
    generalPathEdgeClass_trans]

theorem generalLoopClass_refl (x : X) : geometricLoopHomologyClass (Path.refl x)=0 := by
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [map_zero,generalLoopClass_opcycles,generalPathEdgeClass_refl]

theorem generalLoopClass_homotopic {p q : Path x x} (h : p.Homotopic q) :
    geometricLoopHomologyClass p = geometricLoopHomologyClass q := by
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [generalLoopClass_opcycles,generalLoopClass_opcycles,generalPathEdgeClass_homotopic h]

private def representedLoopSubmodule (b : X) : Submodule (ZMod 2) (geometricSingularH1 X) where
  carrier := {c | ∃ p : Path b b, geometricLoopHomologyClass p=c}
  zero_mem' := ⟨Path.refl b,generalLoopClass_refl b⟩
  add_mem' := by
    rintro a c ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p.trans q,generalLoopClass_trans p q⟩
  smul_mem' := by
    rintro a c ⟨p,rfl⟩
    fin_cases a
    · exact ⟨Path.refl b,by change _ = (0 : ZMod 2) • _; rw [zero_smul,generalLoopClass_refl]⟩
    · exact ⟨p,by change _ = (1 : ZMod 2) • _; rw [one_smul]⟩

variable [PathConnectedSpace X] (b : X)
private def vertexEdge (x : X) : (geometricSingularComplex X).opcycles 1 :=
  generalPathEdgeClass (PathConnectedSpace.somePath b x)

private def singularEdgePath (sig : C(StdSimplex ℝ (Fin 2),X)) :
    Path (sig (.single 0)) (sig (.single 1)) where
  toContinuousMap := sig.comp ⟨StdSimplex.homeomorphI.symm,StdSimplex.homeomorphI.symm.continuous⟩
  source' := by simp
  target' := by simp

omit [PathConnectedSpace X] in
private theorem edgePathClass (sig : C(StdSimplex ℝ (Fin 2),X)) :
    generalPathEdgeClass (singularEdgePath sig)=singularEdgeClass sig := by
  apply congrArg singularEdgeClass
  ext s
  change sig (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI s))=sig s
  rw [Homeomorph.symm_apply_apply]

private def basedEdgeLoop (sig : C(StdSimplex ℝ (Fin 2),X)) : Path b b :=
  (((PathConnectedSpace.somePath b _).trans (singularEdgePath sig)).trans
    (PathConnectedSpace.somePath b _).symm)

private theorem basedEdgeLoop_class (sig : C(StdSimplex ℝ (Fin 2),X)) :
    (geometricSingularComplex X).homologyι 1 (geometricLoopHomologyClass (basedEdgeLoop b sig)) =
      vertexEdge b (sig (.single 0)) + singularEdgeClass sig - vertexEdge b (sig (.single 1)) := by
  rw [generalLoopClass_opcycles,basedEdgeLoop,generalPathEdgeClass_trans,generalPathEdgeClass_trans,
    generalPathEdgeClass_symm,edgePathClass,sub_eq_add_neg]
  rfl

private def vertexCorrection : (geometricSingularComplex X).X 0 ⟶
    (geometricSingularComplex X).opcycles 1 :=
  Sigma.desc (fun sig => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
    (vertexEdge b
      (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌)) sig) (.single 0)))))

private theorem vertexCorrection_vertex (x : X) :
    vertexCorrection b (singularVertexChain x)=vertexEdge b x := by
  have h : (geometricSingularSet X).ιChainComplex (geometricSimplex (ContinuousMap.const _ x)) ≫
      vertexCorrection b=ModuleCat.ofHom
        (LinearMap.toSpanSingleton (ZMod 2) _ (vertexEdge b x)) := by
    simp only [vertexCorrection,SSet.ιChainComplex,colimit.ι_desc]
    change ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
      (vertexEdge b (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌))
          (geometricSimplex (ContinuousMap.const _ x))) (.single 0))))=_
    simp [geometricSimplex]
  have he := congrArg (fun f : spinCoefficient ⟶ (geometricSingularComplex X).opcycles 1 => f 1) h
  change vertexCorrection b (singularVertexChain x)=(1 : ZMod 2) • vertexEdge b x at he
  simpa only [one_smul] using he

private def loopElement (sig : C(StdSimplex ℝ (Fin 2),X)) : representedLoopSubmodule b :=
  ⟨geometricLoopHomologyClass (basedEdgeLoop b sig),basedEdgeLoop b sig,rfl⟩

private def sumBasedLoops : (geometricSingularComplex X).X 1 ⟶
    ModuleCat.of (ZMod 2) (representedLoopSubmodule b) :=
  Sigma.desc (fun sig => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
    (loopElement b ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) sig))))

private def loopInclusion : ModuleCat.of (ZMod 2) (representedLoopSubmodule b) ⟶ geometricSingularH1 X :=
  ModuleCat.ofHom (representedLoopSubmodule b).subtype

private theorem sumBasedLoops_simplex (τ : C(StdSimplex ℝ (Fin 2),X)) :
    sumBasedLoops b (geometricSimplexChain τ) = loopElement b τ := by
  have h : (geometricSingularSet X).ιChainComplex (geometricSimplex τ) ≫ sumBasedLoops b =
      ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ (loopElement b τ)) := by
    simp only [sumBasedLoops,SSet.ιChainComplex,colimit.ι_desc]
    change ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ (loopElement b
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) (geometricSimplex τ))))=_
    simp [geometricSimplex]
  have he := congrArg (fun f : spinCoefficient ⟶ ModuleCat.of (ZMod 2) (representedLoopSubmodule b) => f 1) h
  change sumBasedLoops b (geometricSimplexChain τ)=
    (1 : ZMod 2) • loopElement b τ at he
  simpa only [one_smul] using he

private theorem singularEdgeBasedLoopDecomposition :
    (geometricSingularComplex X).pOpcycles 1 =
      sumBasedLoops b ≫ loopInclusion b ≫ (geometricSingularComplex X).homologyι 1 +
      (geometricSingularComplex X).d 1 0 ≫ vertexCorrection b := by
  apply SSet.chainComplex_hom_ext
  intro sig
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let τ := (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) sig
  have hτ : geometricSimplex τ=sig := Equiv.symm_apply_apply _ sig
  change (geometricSingularComplex X).pOpcycles 1
      ((geometricSingularSet X).ιChainComplex (R:=spinCoefficient) sig 1)=_
  rw [← hτ]
  change singularEdgeClass τ =
    (geometricSingularComplex X).homologyι 1 ((sumBasedLoops b (geometricSimplexChain τ)).1) +
    vertexCorrection b ((geometricSingularComplex X).d 1 0 (geometricSimplexChain τ))
  rw [sumBasedLoops_simplex,geometricSimplexChain_boundary_one,map_sub,
    vertexCorrection_vertex,vertexCorrection_vertex]
  change singularEdgeClass τ =
    (geometricSingularComplex X).homologyι 1 (geometricLoopHomologyClass (basedEdgeLoop b τ)) + _
  rw [basedEdgeLoop_class]
  abel

/-- Every actual singular one-dimensional homology class over F₂ on a path-connected space
is represented by one continuous loop at any prescribed base point. -/
theorem geometricSingularH1_representedByLoop (z : geometricSingularH1 X) :
    ∃ p : Path b b, geometricLoopHomologyClass p=z := by
  obtain ⟨c,rfl⟩ := (ModuleCat.epi_iff_surjective ((geometricSingularComplex X).homologyπ 1)).mp
    inferInstance z
  let s := sumBasedLoops b ((geometricSingularComplex X).iCycles 1 c)
  obtain ⟨p,hp⟩ := s.2
  refine ⟨p,hp.trans ?_⟩
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  have h := congrArg (fun f => (geometricSingularComplex X).iCycles 1 ≫ f)
    (singularEdgeBasedLoopDecomposition b)
  simp only [Preadditive.comp_add,← Category.assoc,
    HomologicalComplex.iCycles_d,zero_comp,add_zero,← HomologicalComplex.homology_π_ι] at h
  exact congrArg (fun f : (geometricSingularComplex X).cycles 1 ⟶
    (geometricSingularComplex X).opcycles 1 => f c) h.symm

/-- A simply connected space has zero actual mod-two singular first homology. -/
theorem geometricSingularH1_subsingleton_of_simplyConnected {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] : Subsingleton (geometricSingularH1 Y) := by
  refine ⟨fun a c => ?_⟩
  let b : Y := Classical.choice (inferInstance : Nonempty Y)
  obtain ⟨p,rfl⟩ := geometricSingularH1_representedByLoop b a
  obtain ⟨q,rfl⟩ := geometricSingularH1_representedByLoop b c
  exact generalLoopClass_homotopic (SimplyConnectedSpace.paths_homotopic p q)

end TwoAxisHelicoid.Paper
