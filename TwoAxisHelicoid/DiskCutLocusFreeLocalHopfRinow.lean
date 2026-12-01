import TwoAxisHelicoid.DiskCutLocusFreeLocalGeodesic

/-!
# Backwards Hopf–Rinow inside a compact Jordan domain bounded by two minimizing geodesics

On an incomplete surface `(M, g)` with nonpositive curvature, a compact Jordan domain `closure Ω`
bounded by two minimizing radial geodesics `γ_α, γ_β` from `p` to `x` may a priori reach outside
any compact distance ball `B̄_R(p)`. Nevertheless, every point `y ∈ closure Ω` is joined to `p` by a
minimizing geodesic staying inside `closure Ω` (`disk_cut_free_local_exists_min_in_closure`).

The proof propagates a minimizing geodesic backwards from `y ∈ Ω` toward `p` using purely local
geodesic spheres (`disk_cut_free_local_exists_radial_intermediate`), compactness continuation in
`closure Ω` (`disk_cut_free_local_mem_expDomain_of_compact`), and velocity matching at broken
minimizers (`disk_cut_free_local_geodesic_extend_match`). Hitting `frontier Ω = γ_α ∪ γ_β` before
`p` forces the reversed geodesic to follow `γ_α` or `γ_β`, contradicting either `y ∈ Ω` or
`disk_cut_free_local_not_min_of_gt`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.Geodesic
  DifferentialGeometry.Geometry.Riemannian.HopfRinow
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- **Backwards Hopf–Rinow inside a compact Jordan domain bounded by two minimizing geodesics.**
Every point `y ∈ closure Ω` has a minimizing radial geodesic `s ↦ framedExpMap g p (s • v)`
(`s ∈ [0, 1]`) with `normalFrame g p v ∈ expDomain g p` staying entirely inside `closure Ω`. -/
theorem disk_cut_free_local_exists_min_in_closure [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {a b : ℂ} (ha_dom : normalFrame g p a ∈ expDomain g p)
    (hb_dom : normalFrame g p b ∈ expDomain g p) (hab : a ≠ b)
    (meet : framedExpMap g p a = framedExpMap g p b)
    (mina : DiskCutFreeMinimizing g p a) (minb : DiskCutFreeMinimizing g p b)
    {Ω : Set M} (openΩ : IsOpen Ω) (compactΩ : IsCompact (closure Ω))
    (edge : ∀ y ∈ frontier Ω, ∃ σ ∈ Icc (0:ℝ) 1,
      y = framedExpMap g p (σ • a) ∨ y = framedExpMap g p (σ • b))
    (front_mem : ∀ σ ∈ Icc (0:ℝ) 1,
      framedExpMap g p (σ • a) ∈ frontier Ω ∧ framedExpMap g p (σ • b) ∈ frontier Ω)
    {y : M} (hy : y ∈ closure Ω) :
    ∃ v : ℂ, normalFrame g p v ∈ expDomain g p ∧ framedExpMap g p v = y ∧
      DiskCutFreeMinimizing g p v ∧ ∀ s ∈ Icc (0:ℝ) 1, framedExpMap g p (s • v) ∈ closure Ω := by
  classical
  have norm_ab : ‖a‖ = ‖b‖ := disk_cut_free_min_norm_eq g p meet mina minb
  have norm_a_pos : 0 < ‖a‖ := by
    by_contra h
    have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h) (norm_nonneg a))
    have hb0 : b = 0 := norm_eq_zero.mp (by rw [← norm_ab, ha0, norm_zero])
    exact hab (ha0.trans hb0.symm)
  by_cases hyΩ : y ∈ Ω
  · -- Case 2: `y ∈ Ω` (open), propagate backwards from `y` toward `p`
    have hyp : y ≠ p := by
      intro eq
      have hpfr : p ∈ frontier Ω := by
        have h := (front_mem 0 ⟨le_rfl, zero_le_one⟩).1
        rwa [zero_smul, disk_cut_free_exp_zero] at h
      exact (disjoint_left.mp (disjoint_interior_frontier (s := Ω))
        (by rw [openΩ.interior_eq]; exact eq ▸ hyΩ)) hpfr
    have hfin : riemannianEDistOf g y p ≠ ⊤ := by
      let := intrinsicSurfaceMetric g
      rw [← intrinsicSurfaceMetric_edist g y p]
      exact edist_ne_top y p
    have hdist_ne : riemannianEDistOf g y p ≠ 0 := by
      intro h0
      let := intrinsicSurfaceMetric g
      have : edist y p = 0 := by rw [intrinsicSurfaceMetric_edist]; exact h0
      exact hyp (edist_eq_zero.mp this)
    set d : ℝ := (riemannianEDistOf g y p).toReal with hd_def
    have hd_pos : 0 < d := ENNReal.toReal_pos hdist_ne hfin
    have hd_eq : riemannianEDistOf g y p = ENNReal.ofReal d := (ENNReal.ofReal_toReal hfin).symm
    obtain ⟨Ry, hRy_pos, hbase⟩ :=
      disk_cut_free_local_exists_radial_intermediate g y p hd_pos hd_eq openΩ hyΩ
    set δ₀ : ℝ := min (Ry / 2) (d / 2) with hδ₀_def
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
    obtain ⟨yb, u, hu_unit, hseg₀, hyb_eq, -, hyb_dyp⟩ :=
      hbase hδ₀_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    set A : Set ℝ := {t : ℝ | t ∈ Icc (0:ℝ) d ∧ t • u ∈ expDomain g y ∧
      (∀ s ∈ Ico (0:ℝ) t, expMap g y (s • u) ∈ Ω) ∧
      (riemannianEDistOf g (expMap g y (t • u)) p).toReal = d - t} with hA_def
    have hδ₀_A : δ₀ ∈ A := by
      refine ⟨⟨hδ₀_pos.le, (min_le_right _ _).trans (by linarith)⟩,
        (hseg₀ δ₀ ⟨hδ₀_pos.le, le_rfl⟩).1, fun s hs => (hseg₀ s ⟨hs.1, hs.2.le⟩).2, ?_⟩
      rw [← hyb_eq, hyb_dyp, ENNReal.toReal_ofReal (by
        have := min_le_right (Ry / 2) (d / 2); linarith)]
    have hA_ne : A.Nonempty := ⟨δ₀, hδ₀_A⟩
    have hA_bdd : BddAbove A := ⟨d, fun t ht => ht.1.2⟩
    set t₀ : ℝ := sSup A with ht₀_def
    have ht₀_ge_δ₀ : δ₀ ≤ t₀ := le_csSup hA_bdd hδ₀_A
    have ht₀_pos : 0 < t₀ := hδ₀_pos.trans_le ht₀_ge_δ₀
    have ht₀_le_d : t₀ ≤ d := csSup_le hA_ne fun t ht => ht.1.2
    have hbelow (s : ℝ) (hs : s ∈ Ico (0:ℝ) t₀) :
        s • u ∈ expDomain g y ∧ expMap g y (s • u) ∈ Ω := by
      obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup hA_ne hs.2
      have hs_dom : s • u ∈ expDomain g y := by
        have ht_pos : 0 < t := hs.1.trans_lt hst
        have h := smul_mem_expDomain htA.2.1 (c := s / t)
          ⟨div_nonneg hs.1 ht_pos.le, (div_le_one ht_pos).mpr hst.le⟩
        rwa [smul_smul, div_mul_cancel₀ s ht_pos.ne'] at h
      exact ⟨hs_dom, htA.2.2.1 s ⟨hs.1, hst⟩⟩
    have ht₀_dom : t₀ • u ∈ expDomain g y := by
      refine disk_cut_free_local_mem_expDomain_of_compact g y compactΩ (t₀ • u) ?_
      intro s hs _
      rw [smul_smul]
      exact subset_closure (hbelow (s * t₀) ⟨mul_nonneg hs.1.le ht₀_pos.le,
        (mul_lt_iff_lt_one_left ht₀_pos).mpr hs.2⟩).2
    set c : M := expMap g y (t₀ • u) with hc_def
    have hcurve_cont : ContinuousAt (fun t : ℝ => expMap g y (t • u)) t₀ := by
      have h1 : ContinuousAt (fun t : ℝ => (t • u : ℂ)) t₀ :=
        (continuous_id.smul continuous_const).continuousAt
      exact (contMDiffAt_expMap g y ht₀_dom).continuousAt.comp
        (f := fun t : ℝ => (t • u : ℂ)) h1
    have hc_cl : c ∈ closure Ω := by
      refine mem_closure_of_tendsto (hcurve_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₀))) ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
      exact (hbelow t ⟨ht.1.le, ht.2⟩).2
    have hcp_fin : riemannianEDistOf g c p ≠ ⊤ := by
      let := intrinsicSurfaceMetric g
      rw [← intrinsicSurfaceMetric_edist g c p]
      exact edist_ne_top c p
    have hc_dist_real : (riemannianEDistOf g c p).toReal = d - t₀ := by
      have hcont_dist : ContinuousAt (fun t : ℝ => (riemannianEDistOf g (expMap g y (t • u)) p).toReal) t₀ := by
        have hc1 : Continuous (fun z : M => riemannianEDistOf g z p) := by
          have : (fun z : M => riemannianEDistOf g z p) = fun z => riemannianEDistOf g p z :=
            funext fun z => riemannianEDistOf_comm g z p
          rw [this]; exact disk_cut_free_dist_continuous g p
        have hc2 : ContinuousAt (fun t : ℝ => riemannianEDistOf g (expMap g y (t • u)) p) t₀ :=
          hc1.continuousAt.comp (f := fun t : ℝ => expMap g y (t • u)) hcurve_cont
        exact (ENNReal.continuousAt_toReal hcp_fin).comp
          (f := fun t : ℝ => riemannianEDistOf g (expMap g y (t • u)) p) hc2
      have hmem_cl : t₀ ∈ closure A := csSup_mem_closure hA_ne hA_bdd
      obtain ⟨ts, htsA, hts_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
      have l1 : Tendsto (fun n => (riemannianEDistOf g (expMap g y (ts n • u)) p).toReal) atTop
          (𝓝 (riemannianEDistOf g c p).toReal) := hcont_dist.tendsto.comp hts_lim
      have l2 : Tendsto (fun n => d - ts n) atTop (𝓝 (d - t₀)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.comp hts_lim
      exact tendsto_nhds_unique (l1.congr fun n => (htsA n).2.2.2) l2
    have ht₀_eq_d : t₀ = d := by
      by_contra hne
      have ht₀_lt : t₀ < d := lt_of_le_of_ne ht₀_le_d hne
      set ρc : ℝ := d - t₀ with hρc_def
      have hρc_pos : 0 < ρc := sub_pos.mpr ht₀_lt
      have hcp_eq : riemannianEDistOf g c p = ENNReal.ofReal ρc := by
        rw [← hc_dist_real, ENNReal.ofReal_toReal hcp_fin]
      have hyc_eq : riemannianEDistOf g y c = ENNReal.ofReal t₀ := by
        apply le_antisymm
        · set z_u : ℂ := (normalFrame g y).symm (t₀ • u)
          have hzu_eq : normalFrame g y z_u = t₀ • u := ContinuousLinearEquiv.apply_symm_apply _ _
          have hzu_norm : ‖z_u‖ = t₀ := by
            have h := normalFrame_sqrt g y z_u
            rw [hzu_eq, sqrt_gInner_smul_self (I := 𝓘(ℝ,ℂ)) g y ht₀_pos.le u, hu_unit,
              Real.sqrt_one, mul_one] at h
            exact h.symm
          have hle := disk_cut_free_local_dist_le g y (hzu_eq.symm ▸ ht₀_dom)
          rwa [framedExpMap_apply, hzu_eq, hzu_norm] at hle
        · have htri := riemannianEDistOf_triangle g y c p
          rw [hd_eq, hcp_eq] at htri
          have hsplit : ENNReal.ofReal d = ENNReal.ofReal t₀ + ENNReal.ofReal ρc := by
            rw [← ENNReal.ofReal_add ht₀_pos.le hρc_pos.le]; congr 1; rw [hρc_def]; ring
          rw [hsplit] at htri
          exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htri
      by_cases hcΩ : c ∈ Ω
      · -- Subcase (i): `c ∈ Ω` — extend strictly past `t₀`
        obtain ⟨Rc, hRc_pos, hcjump⟩ :=
          disk_cut_free_local_exists_radial_intermediate g c p hρc_pos hcp_eq openΩ hcΩ
        set δ' : ℝ := min (Rc / 2) (ρc / 2) with hδ'_def
        have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
        have hδ'_lt_ρc : δ' < ρc := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        obtain ⟨y₁, w₂, hw₂_unit, hseg', hy₁_eq, hy₁_dcy, hy₁_dyp⟩ :=
          hcjump hδ'_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hδ'_lt_ρc
        have hyy₁_eq : riemannianEDistOf g y y₁ = ENNReal.ofReal (t₀ + δ') := by
          apply le_antisymm
          · have htri := riemannianEDistOf_triangle g y c y₁
            rw [hyc_eq, hy₁_dcy, ← ENNReal.ofReal_add ht₀_pos.le hδ'_pos.le] at htri
            exact htri
          · have htri := riemannianEDistOf_triangle g y y₁ p
            rw [hd_eq, hy₁_dyp] at htri
            have hsplit : ENNReal.ofReal d = ENNReal.ofReal (t₀ + δ') + ENNReal.ofReal (ρc - δ') := by
              rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
              congr 1; rw [hρc_def]; ring
            rw [hsplit] at htri
            exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htri
        obtain ⟨hext_dom, hext_eq⟩ := disk_cut_free_local_geodesic_extend_match g hu_unit ht₀_pos
          ht₀_dom hw₂_unit hδ'_pos (hseg' δ' ⟨hδ'_pos.le, le_rfl⟩).1
          (by rw [← hy₁_eq]; exact hyy₁_eq)
        have hmem_new : t₀ + δ' ∈ A := by
          refine ⟨⟨by linarith, by rw [hρc_def] at hδ'_lt_ρc; linarith⟩, hext_dom, ?_, ?_⟩
          · intro s hs
            rcases lt_or_ge s t₀ with hlt | hge
            · exact (hbelow s ⟨hs.1, hlt⟩).2
            · have hs' : s - t₀ ∈ Icc (0:ℝ) δ' := ⟨sub_nonneg.mpr hge, by linarith [hs.2]⟩
              have he := hext_eq (s - t₀) hs'
              rw [add_sub_cancel] at he
              rw [he]
              exact (hseg' (s - t₀) hs').2
          · have he := hext_eq δ' ⟨hδ'_pos.le, le_rfl⟩
            rw [he, ← hy₁_eq, hy₁_dyp, ENNReal.toReal_ofReal (by linarith)]
            rw [hρc_def]; ring
        have hle := le_csSup hA_bdd hmem_new
        linarith
      · -- Subcase (ii): `c ∈ frontier Ω = γ_α ∪ γ_β` — impossible!
        have hc_fr : c ∈ frontier Ω := ⟨hc_cl, by rw [openΩ.interior_eq]; exact hcΩ⟩
        have stop_on_edge (e₁ e₂ : ℂ) (he₁ : normalFrame g p e₁ ∈ expDomain g p)
            (he₂ : normalFrame g p e₂ ∈ expDomain g p) (hne : e₁ ≠ e₂)
            (hsame : framedExpMap g p e₁ = framedExpMap g p e₂)
            (mine₁ : DiskCutFreeMinimizing g p e₁) (mine₂ : DiskCutFreeMinimizing g p e₂)
            (he₁_fr : ∀ σ ∈ Icc (0:ℝ) 1, framedExpMap g p (σ • e₁) ∈ frontier Ω)
            (he₁_pos : 0 < ‖e₁‖) {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1)
            (hc_eq : c = framedExpMap g p (σ • e₁)) : False := by
          have hσe₁_min : DiskCutFreeMinimizing g p (σ • e₁) :=
            disk_cut_free_local_min_smul g p he₁ mine₁ hσ
          have hσ_norm : σ * ‖e₁‖ = ρc := by
            unfold DiskCutFreeMinimizing at hσe₁_min
            rw [← hc_eq, riemannianEDistOf_comm, hcp_eq, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hσ.1] at hσe₁_min
            exact (ENNReal.ofReal_eq_ofReal_iff hρc_pos.le (mul_nonneg hσ.1 (norm_nonneg e₁))).mp
              hσe₁_min |>.symm
          set u₁ : TangentSpace 𝓘(ℝ,ℂ) p := (‖e₁‖⁻¹ : ℝ) • normalFrame g p e₁ with hu₁_def
          have hu₁_unit : g.inner p u₁ u₁ = 1 := by
            rw [hu₁_def, gInner_smul_self (I := 𝓘(ℝ,ℂ)) g p ‖e₁‖⁻¹ _, normalFrame_normSq,
              ← mul_pow, inv_mul_cancel₀ he₁_pos.ne', one_pow]
          have hρc_u₁_eq : ρc • u₁ = normalFrame g p (σ • e₁) := by
            rw [hu₁_def, smul_smul, ← hσ_norm, map_smul]
            congr 1
            field_simp [he₁_pos.ne']
          have hρc_u₁_dom : ρc • u₁ ∈ expDomain g p := by
            rw [hρc_u₁_eq]; exact disk_cut_free_local_smul_mem g p he₁ hσ
          have hρc_u₁_end : expMap g p (ρc • u₁) = c := by
            rw [hρc_u₁_eq, ← framedExpMap_apply, ← hc_eq]
          obtain ⟨v_rev, hv_rev_dom, hv_rev_norm, hv_rev_eq⟩ :=
            disk_cut_free_local_reverse_geodesic g hu₁_unit hρc_pos hρc_u₁_dom hρc_u₁_end
          set w₂ : TangentSpace 𝓘(ℝ,ℂ) c := (ρc⁻¹ : ℝ) • normalFrame g c v_rev with hw₂_def
          have hw₂_unit : g.inner c w₂ w₂ = 1 := by
            rw [hw₂_def, gInner_smul_self (I := 𝓘(ℝ,ℂ)) g c ρc⁻¹ _, normalFrame_normSq,
              hv_rev_norm, ← mul_pow, inv_mul_cancel₀ hρc_pos.ne', one_pow]
          have hρc_w₂_eq : ρc • w₂ = normalFrame g c v_rev := by
            rw [hw₂_def, smul_smul, mul_inv_cancel₀ hρc_pos.ne', one_smul]
          have hρc_w₂_dom : ρc • w₂ ∈ expDomain g c := hρc_w₂_eq.symm ▸ hv_rev_dom
          have hρc_w₂_end : expMap g c (ρc • w₂) = p := by
            have h1 := hv_rev_eq 1 ⟨zero_le_one, le_rfl⟩
            rw [one_smul, framedExpMap_apply, ← hρc_w₂_eq, sub_self, zero_mul, zero_smul,
              expMap_zero] at h1
            exact h1
          obtain ⟨hd_u_dom, hd_u_eq⟩ := disk_cut_free_local_geodesic_extend_match g hu_unit
            ht₀_pos ht₀_dom hw₂_unit hρc_pos hρc_w₂_dom
            (by rw [hρc_w₂_end, hρc_def, add_sub_cancel]; exact hd_eq)
          have hd_u_dom' : d • u ∈ expDomain g y := by
            rwa [hρc_def, add_sub_cancel] at hd_u_dom
          have hd_u_end : expMap g y (d • u) = p := by
            have h := hd_u_eq ρc ⟨hρc_pos.le, le_rfl⟩
            rw [hρc_def, add_sub_cancel] at h
            exact h.trans hρc_w₂_end
          obtain ⟨v_full, hv_full_dom, hv_full_norm, hv_full_eq⟩ :=
            disk_cut_free_local_reverse_geodesic g hu_unit hd_pos hd_u_dom' hd_u_end
          have hmatch_seg : ∀ s ∈ Icc (0:ℝ) (ρc / d),
              framedExpMap g p (s • v_full) = framedExpMap g p ((s * d / ‖e₁‖) • e₁) := by
            intro s hs
            have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans ((div_le_one hd_pos).mpr (by rw [hρc_def]; linarith))⟩
            rw [hv_full_eq s hs1]
            have hrem : (1 - s) * d = t₀ + (ρc - s * d) := by rw [hρc_def]; ring
            have hrem_Icc : ρc - s * d ∈ Icc (0:ℝ) ρc :=
              ⟨by have := (le_div_iff₀ hd_pos).mp hs.2; linarith, by nlinarith [hs.1, hd_pos]⟩
            rw [hrem, hd_u_eq (ρc - s * d) hrem_Icc]
            have hfrac_Icc : (ρc - s * d) / ρc ∈ Icc (0:ℝ) 1 :=
              ⟨div_nonneg hrem_Icc.1 hρc_pos.le, (div_le_one hρc_pos).mpr hrem_Icc.2⟩
            have hrev_at := hv_rev_eq ((ρc - s * d) / ρc) hfrac_Icc
            have hsc : (ρc - s * d) • w₂ = normalFrame g c (((ρc - s * d) / ρc) • v_rev) := by
              rw [map_smul, hw₂_def, smul_smul, div_eq_mul_inv]
            rw [hsc, ← framedExpMap_apply, hrev_at]
            have hsc2 : (1 - (ρc - s * d) / ρc) * ρc = s * d := by field_simp [hρc_pos.ne']; ring
            rw [hsc2, hu₁_def, smul_smul, ← map_smul, ← framedExpMap_apply, ← div_eq_mul_inv]
          have hv_eq_scaled : v_full = (d / ‖e₁‖) • e₁ := by
            have hr_pos : 0 < ρc / d := div_pos hρc_pos hd_pos
            obtain ⟨U, hU, hinj0⟩ := disk_cut_free_local_locally_injective g p nonpositive
              (by rw [map_zero]; exact zero_mem_expDomain g p)
            have h1 : ∀ᶠ s in 𝓝 (0:ℝ), s • v_full ∈ U :=
              (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
                (by change U ∈ 𝓝 ((0:ℝ) • v_full); rw [zero_smul]; exact hU)
            have h2 : ∀ᶠ s in 𝓝 (0:ℝ), s • ((d / ‖e₁‖) • e₁) ∈ U :=
              (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
                (by change U ∈ 𝓝 ((0:ℝ) • ((d / ‖e₁‖) • e₁)); rw [zero_smul]; exact hU)
            have h1' : ∀ᶠ s in 𝓝[>] (0:ℝ), s • v_full ∈ U := nhdsWithin_le_nhds h1
            have h2' : ∀ᶠ s in 𝓝[>] (0:ℝ), s • ((d / ‖e₁‖) • e₁) ∈ U := nhdsWithin_le_nhds h2
            obtain ⟨s, hs1, hs2, hspos, hsle⟩ :=
              (h1'.and (h2'.and (Ioc_mem_nhdsGT hr_pos))).exists
            have hsame_s : framedExpMap g p (s • v_full) =
                framedExpMap g p (s • ((d / ‖e₁‖) • e₁)) := by
              have h := hmatch_seg s ⟨hspos.le, hsle⟩
              rw [smul_smul]
              convert h using 3
              ring
            exact smul_right_injective ℂ hspos.ne' (hinj0 hs1 hs2 hsame_s)
          have hv_full_y : framedExpMap g p v_full = y := by
            have h := hv_full_eq 1 ⟨zero_le_one, le_rfl⟩
            rwa [one_smul, sub_self, zero_mul, zero_smul, expMap_zero] at h
          have hv_full_min : DiskCutFreeMinimizing g p v_full := by
            unfold DiskCutFreeMinimizing
            rw [hv_full_y, hv_full_norm, riemannianEDistOf_comm, hd_eq]
          rcases le_or_gt d ‖e₁‖ with hle | hgt
          · have hmem_fr : y ∈ frontier Ω := by
              rw [← hv_full_y, hv_eq_scaled]
              exact he₁_fr (d / ‖e₁‖) ⟨div_nonneg hd_pos.le he₁_pos.le, (div_le_one he₁_pos).mpr hle⟩
            exact (disjoint_left.mp (disjoint_interior_frontier (s := Ω))
              (by rw [openΩ.interior_eq]; exact hyΩ)) hmem_fr
          · rw [hv_eq_scaled] at hv_full_dom hv_full_min
            exact disk_cut_free_local_not_min_of_gt g p nonpositive he₁ he₂ hne hsame mine₁ mine₂
              ((one_lt_div he₁_pos).mpr hgt) hv_full_dom hv_full_min
        obtain ⟨σ, hσ, hca | hcb⟩ := edge c hc_fr
        · exact stop_on_edge a b ha_dom hb_dom hab meet mina minb
            (fun s hs => (front_mem s hs).1) norm_a_pos hσ hca
        · exact stop_on_edge b a hb_dom ha_dom hab.symm meet.symm minb mina
            (fun s hs => (front_mem s hs).2) (norm_ab ▸ norm_a_pos) hσ hcb
    -- Now `t₀ = d`; reverse the geodesic `y → p` to obtain `v` from `p` to `y`
    have hd_u_dom : d • u ∈ expDomain g y := ht₀_eq_d ▸ ht₀_dom
    have hcp_zero : riemannianEDistOf g c p = 0 := by
      have h0 : (riemannianEDistOf g c p).toReal = 0 := by rw [hc_dist_real, ht₀_eq_d, sub_self]
      exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hcp_fin
    have hc_eq_p : c = p := by
      let := intrinsicSurfaceMetric g
      have : edist c p = 0 := by rw [intrinsicSurfaceMetric_edist]; exact hcp_zero
      exact edist_eq_zero.mp this
    have hd_u_end : expMap g y (d • u) = p := by
      rw [← ht₀_eq_d]; exact hc_eq_p
    obtain ⟨v, hv_dom, hv_norm, hv_eq⟩ :=
      disk_cut_free_local_reverse_geodesic g hu_unit hd_pos hd_u_dom hd_u_end
    refine ⟨v, hv_dom, ?_, ?_, ?_⟩
    · have h := hv_eq 1 ⟨zero_le_one, le_rfl⟩
      rwa [one_smul, sub_self, zero_mul, zero_smul, expMap_zero] at h
    · unfold DiskCutFreeMinimizing
      have h := hv_eq 1 ⟨zero_le_one, le_rfl⟩
      rw [one_smul, sub_self, zero_mul, zero_smul, expMap_zero] at h
      rw [h, hv_norm, riemannianEDistOf_comm, hd_eq]
    · intro s hs
      rw [hv_eq s hs]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [sub_zero, one_mul, hd_u_end]
        exact frontier_subset_closure (by
          have h := (front_mem 0 ⟨le_rfl, zero_le_one⟩).1
          rwa [zero_smul, disk_cut_free_exp_zero] at h)
      · have hlt : (1 - s) * d < t₀ := by rw [ht₀_eq_d]; nlinarith [hd_pos]
        exact subset_closure (hbelow ((1 - s) * d) ⟨mul_nonneg (sub_nonneg.mpr hs.2) hd_pos.le, hlt⟩).2
  · -- Case 1: `y ∈ frontier Ω`
    have hy_fr : y ∈ frontier Ω := ⟨hy, by rw [openΩ.interior_eq]; exact hyΩ⟩
    obtain ⟨σ, hσ, rfl | rfl⟩ := edge y hy_fr
    · refine ⟨σ • a, disk_cut_free_local_smul_mem g p ha_dom hσ, rfl,
        disk_cut_free_local_min_smul g p ha_dom mina hσ, fun s hs => ?_⟩
      rw [smul_smul]
      exact frontier_subset_closure (front_mem (s * σ)
        ⟨mul_nonneg hs.1 hσ.1, by nlinarith [hs.1, hs.2, hσ.1, hσ.2]⟩).1
    · refine ⟨σ • b, disk_cut_free_local_smul_mem g p hb_dom hσ, rfl,
        disk_cut_free_local_min_smul g p hb_dom minb hσ, fun s hs => ?_⟩
      rw [smul_smul]
      exact frontier_subset_closure (front_mem (s * σ)
        ⟨mul_nonneg hs.1 hσ.1, by nlinarith [hs.1, hs.2, hσ.1, hσ.2]⟩).2

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disk_cut_free_local_exists_min_in_closure
