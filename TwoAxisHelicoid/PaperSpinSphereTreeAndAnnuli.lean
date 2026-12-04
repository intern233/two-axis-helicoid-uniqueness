import TwoAxisHelicoid.PaperSpinPhysicalNonTreeCollars
import TwoAxisHelicoid.PaperSpinSphereHandlePresentation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric
open scoped Manifold ContDiff
variable {Y V:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {J:V→Type} (A:SpinSphericalCutAssembly Y V J)
namespace SpinSphericalCutAssembly
variable {U:Set (Σv:V,J v)} (tree:SpinPortGrowth Sigma.fst A.pairing univ U)
def treeCenterSet:Set Y:=(A.severedTreeAtlas (tree.closed_partner A.twice)).body univ

theorem shell_cover (y:Y):y∈A.treeCenterSet tree ∨ ∃h:SpinFreeSeam A.pairing U,y∈A.armShell h.1:=by
  obtain ⟨v,z,m,rfl⟩:=A.cover y
  let B:=A.block v
  let H:=A.severedEnds U v
  have cover':z∈(B.trimSet H).core∪⋃j:↥H,B.collarShell j.1 (B.insideRadius j.1):=B.trimSet_cover H ▸ m
  rcases cover' with a|b
  · exact Or.inl ⟨v,mem_univ _,z,a,rfl⟩
  · obtain ⟨j,zj⟩:=mem_iUnion.mp b
    exact Or.inr ⟨⟨⟨v,j.1⟩,j.2⟩,z,zj,rfl⟩

theorem free_partner_uncut (h:SpinFreeSeam A.pairing U):(A.pairing h.1).2∉A.severedEnds U (A.pairing h.1).1:=by
  intro m
  have eq:h.1=A.pairing h.1:=h.2.2.symm.trans (((spinOrbitHead_flip A.pairing A.twice h.1).symm).trans m.2)
  exact A.distinct h.1 (congrArg Sigma.fst eq.symm)

theorem shell_inner (h:SpinFreeSeam A.pairing U):A.port h.1=A.trunkRim U (A.pairing h.1):=by
  rw [A.trunkRim_original (A.pairing h.1) (A.free_partner_uncut h)]
  exact A.circles h.1

theorem shell_boundary (h:SpinFreeSeam A.pairing U):A.treeCenterSet tree∩A.armShell h.1=
    A.trunkRim U (A.pairing h.1)∪A.trunkRim U h.1:=by
  let p:=h.1
  have cap:A.trunkPart U p.1∩A.armShell p=A.trunkRim U p:=A.owner_trunk_meets_shell p h.2
  have incl (q:Σv:V,J v):A.trunkRim U q⊆A.treeCenterSet tree:=fun y ky=>⟨q.1,mem_univ _,image_mono ((A.severedBlock U q.1).circle_inside q.2) ky⟩
  have inner:A.port p⊆A.armShell p:=by
    rintro _ ⟨z,⟨w,hw,rfl⟩,rfl⟩
    have normw:‖w‖=(A.block p.1).cut p.2:=by simpa only [mem_sphere,dist_zero_right] using hw
    exact ⟨_,⟨w,⟨normw.ge,normw.le.trans ((A.block p.1).cut_lt_inside p.2).le⟩,rfl⟩,rfl⟩
  ext y;constructor
  · rintro ⟨⟨v,_,vy⟩,hy⟩
    by_cases pw:p.1=v
    · exact Or.inr (cap ▸ (show y∈A.trunkPart U p.1∩A.armShell p from ⟨pw.symm ▸ vy,hy⟩))
    · have old:= (A.common_old_port pw hy (A.trunkPart_subset U v vy)).2
      exact Or.inl (A.shell_inner h ▸ old)
  · rintro (q|q)
    · exact ⟨incl _ q,inner ((A.shell_inner h).symm ▸ q)⟩
    · exact ⟨incl _ q,(show y∈A.trunkPart U p.1∩A.armShell p from cap.symm ▸ q).2⟩

include tree in
theorem handle_indexing:
    ∃e:↥(Uᶜ)≃(SpinFreeSeam A.pairing U×Bool),
      ∀h,(e.symm (h,false)).1=A.pairing h.1 ∧ (e.symm (h,true)).1=h.1:=by
  have free:∀p,A.pairing p≠p:=fun p eq=>A.distinct p (congrArg Sigma.fst eq)
  obtain ⟨f,hf⟩:=spin_free_seam_split A.pairing A.twice free U (tree.closed_partner A.twice)
  let swap:(SpinFreeSeam A.pairing U×Bool)≃(SpinFreeSeam A.pairing U×Bool):=Equiv.prodCongr (Equiv.refl _) Equiv.boolNot
  exact ⟨f.symm.trans swap,fun h=>⟨(hf h).2,congrArg Subtype.val (hf h).1⟩⟩

include tree in
theorem surface_handle_presentation [T2Space Y]:Nonempty (SpinSphereHandlePresentation Y (SpinFreeSeam A.pairing U)):=by
  obtain ⟨M⟩:=A.one_sphere_after_severing tree
  obtain ⟨e,ei⟩:=A.handle_indexing tree
  let target (h:SpinFreeSeam A.pairing U):=A.block h.1.1
  let θ (h:SpinFreeSeam A.pairing U):=A.chart h.1.1
  let b (h:SpinFreeSeam A.pairing U):=spinConcentricAnnulus ((target h).positive h.1.2) ((target h).cut_lt_inside h.1.2)
  let c (h:SpinFreeSeam A.pairing U):=(target h).annularChart (θ h) h.1.2
  have center:spinSphericalPiece (M.block.relabelBy e) M.chart=A.treeCenterSet tree:=
    (congrArg (fun s=>M.chart.symm '' s) (M.block.relabel_core e)).trans M.piece
  have cr (h:SpinFreeSeam A.pairing U) (bool:Bool):spinSphericalPort (M.block.relabelBy e) M.chart (h,bool)=A.trunkRim U (e.symm (h,bool)).1:=M.ports _
  have outer (h:SpinFreeSeam A.pairing U):spinSphericalPort (b h) (c h) true=A.trunkRim U h.1:=by
    let B:=target h
    have t:=(B.annular_outer_port (θ h) h.1.2 (B.cut_lt_inside h.1.2) (B.inside_lt_margin h.1.2))
    apply t.trans
    exact congrArg (fun r=> (θ h).symm '' ((B.disk h.1.2).chart.symm '' sphere (0:ℂ) r)) ((B.trim_cut _ _ _).trans (B.trimSet_cut _ h.2).symm)
  have rim (h:SpinFreeSeam A.pairing U) (bool:Bool):spinSphericalPort (M.block.relabelBy e) M.chart (h,bool)=spinSphericalPort (b h) (c h) bool:=by
    rw [cr];cases bool
    · rw [(ei h).1,←A.shell_inner h];exact ((target h).annular_inner_port (θ h) h.1.2 ((target h).cut_lt_inside h.1.2)).symm
    · rw [(ei h).2];exact (outer h).symm
  have arm (h:SpinFreeSeam A.pairing U):spinSphericalPiece (b h) (c h)=A.armShell h.1:=(target h).annular_piece (θ h) h.1.2 ((target h).cut_lt_inside h.1.2)
  refine ⟨M.block.relabelBy e,M.chart,(M.block.relabel_core e).symm ▸ M.target,b,c,fun h=>(target h).annular_target (θ h) (A.target _) _ _ ((target h).inside_lt_margin h.1.2),rim,?_,?_,?_⟩
  · intro y;rw [center];rcases A.shell_cover tree y with q|⟨h,m⟩
    · exact Or.inl q
    · exact Or.inr ⟨h,(arm h).symm ▸ m⟩
  · intro h k ne;rw [arm h,arm k];exact A.disjoint_free_shells U h k ne
  · intro h;rw [center,arm h,cr,cr,(ei h).1,(ei h).2];exact A.shell_boundary tree h
end SpinSphericalCutAssembly
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSphericalCutAssembly.surface_handle_presentation
