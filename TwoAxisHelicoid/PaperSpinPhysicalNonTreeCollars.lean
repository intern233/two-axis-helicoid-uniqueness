import TwoAxisHelicoid.PaperSpinTrimmedTreeAtlas
import TwoAxisHelicoid.PaperSpinCutPortAnnularChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric
open scoped ContDiff Manifold
variable {Y V:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {J:V→Type} (A:SpinSphericalCutAssembly Y V J)
namespace SpinSphericalCutAssembly
def armShell (p:Σv:V,J v):Set Y:= (A.chart p.1).symm '' (A.block p.1).collarShell p.2 ((A.block p.1).insideRadius p.2)
theorem armShell_part (p:Σv:V,J v):A.armShell p⊆A.pieces p.1:=image_mono ((A.block p.1).collarShell_core _ ((A.block p.1).inside_lt_margin p.2).le)

theorem armShell_chart_injective (p:Σv:V,J v) {z t:SpinRiemannSphere} (zs:z∈(A.block p.1).core)
    (tc:t∈(A.block p.1).collarShell p.2 ((A.block p.1).insideRadius p.2)) (e:(A.chart p.1).symm z=(A.chart p.1).symm t):z=t:=
  (A.chart p.1).symm.toOpenPartialHomeomorph.injOn (A.target _ zs)
    (A.target _ ((A.block _).collarShell_core _ ((A.block _).inside_lt_margin p.2).le tc)) e

theorem touching_port_eq {v:V} {i j:J v} {y:Y} (port:y∈A.port ⟨v,i⟩) (shell:y∈A.armShell ⟨v,j⟩):i=j:=by
  by_contra ne
  obtain ⟨z,zi,rfl⟩:=port
  obtain ⟨t,tj,eq⟩:=shell
  have eq':z=t:=A.armShell_chart_injective ⟨v,j⟩ ((A.block _).circle_inside _ zi) tj eq.symm
  exact disjoint_left.mp ((A.block v).other_circle_avoids_shell j ((A.block _).inside_lt_margin j).le ne) zi (eq'.symm ▸ tj)

theorem common_old_port {p:Σv:V,J v} {w:V} (ne:p.1≠w) {y:Y} (ys:y∈A.armShell p) (yw:y∈A.pieces w):
    (A.pairing p).1=w ∧ y∈A.port p:=by
  obtain ⟨i,iw,yi⟩:=A.overlap p.1 w ne y (A.armShell_part p ys) yw
  have eq:i=p.2:=A.touching_port_eq yi ys
  subst i;exact ⟨iw,yi⟩

theorem distinct_shells_disjoint_same_vertex (v:V) (i j:J v) (ne:i≠j):Disjoint (A.armShell ⟨v,i⟩) (A.armShell ⟨v,j⟩):=by
  apply disjoint_left.mpr
  rintro _ ⟨z,zi,rfl⟩ ⟨t,tj,eq⟩
  let B:=A.block v
  have eq':z=t:=A.armShell_chart_injective ⟨v,j⟩ (B.collarShell_core i (B.inside_lt_margin i).le zi) tj eq.symm
  have sub (k:J v):B.collarShell k (B.insideRadius k)⊆(B.disk k).disk (B.disk k).radius:=by
    rintro _ ⟨z,m,rfl⟩
    exact ⟨z,by rw [mem_closedBall,dist_zero_right];exact m.2.trans (B.inside_lt_margin k).le,rfl⟩
  exact disjoint_left.mp (B.apart i j ne) (sub i zi) (eq'.symm ▸ sub j tj)

theorem disjoint_free_shells (U:Set (Σv:V,J v)) (h k:SpinFreeSeam A.pairing U) (ne:h≠k):Disjoint (A.armShell h.1) (A.armShell k.1):=by
  by_cases eq:h.1.1=k.1.1
  · obtain ⟨⟨v,i⟩,hi⟩:=h;obtain ⟨⟨w,j⟩,kj⟩:=k
    change v=w at eq;subst w
    exact A.distinct_shells_disjoint_same_vertex v i j (fun e=>ne (Subtype.ext (congrArg (Sigma.mk v) e)))
  · apply disjoint_left.mpr
    intro y yh yk
    obtain ⟨target,port⟩:=A.common_old_port eq yh (A.armShell_part _ yk)
    have same:A.port h.1=A.port (A.pairing h.1):=A.circles h.1
    have mate:y∈A.port (A.pairing h.1):=same ▸ port
    have inj {p q:Σv:V,J v} (w:p.1=q.1) (py:y∈A.port p) (qy:y∈A.armShell q):p=q:=by
      obtain ⟨v,i⟩:=p;obtain ⟨z,j⟩:=q;change v=z at w;subst z
      exact congrArg (Sigma.mk v) (A.touching_port_eq py qy)
    have hk:A.pairing h.1=k.1:=inj target mate yk
    apply ne
    exact Subtype.ext (h.2.2.symm.trans (((spinOrbitHead_flip A.pairing A.twice h.1).symm.trans (congrArg (spinOrbitHead A.pairing) hk)).trans k.2.2))

theorem owner_trunk_meets_shell {U:Set (Σv:V,J v)} (p:Σv:V,J v) (cut:p.2∈A.severedEnds U p.1):
    A.trunkPart U p.1∩A.armShell p=A.trunkRim U p:=by
  let v:=p.1
  let B:=A.block v
  have align:=B.trimSet_collar_inter (A.severedEnds U v) cut
  ext y;constructor
  · rintro ⟨⟨z,zp,rfl⟩,⟨t,ts,e⟩⟩
    have eq:z=t:=A.armShell_chart_injective p (B.trimSet_core_subset _ zp) ts e.symm
    exact ⟨z,align ▸ (show z∈(B.trimSet _).core∩B.collarShell p.2 (B.insideRadius p.2) from ⟨zp,eq.symm ▸ ts⟩),rfl⟩
  · rintro ⟨z,zc,rfl⟩
    have both:z∈(B.trimSet _).core∩B.collarShell p.2 (B.insideRadius p.2):=align.symm ▸ zc
    exact ⟨⟨z,both.1,rfl⟩,⟨z,both.2,rfl⟩⟩
end SpinSphericalCutAssembly
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSphericalCutAssembly.disjoint_free_shells
#print axioms TwoAxisHelicoid.Paper.SpinSphericalCutAssembly.owner_trunk_meets_shell
