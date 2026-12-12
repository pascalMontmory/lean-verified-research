import Transport
import Envelope
namespace EnincaVortex.Engine
open Set Filter Topology
variable {N F : ℝ → ℝ → ℝ} {M D a b : ℝ}

-- U first, V second. N is the normalized total mass flow.
structure Disk (N F : ℝ → ℝ → ℝ) (M a b : ℝ) : Prop where
  axial : ∀ v ∈ Icc a b, StrictMonoOn (fun u => N u v) (Ici 0)
  atSpeed : ∀ v ∈ Icc a b, Continuous (fun u => N u v)
  atSupply : ∀ u, ContinuousOn (N u) (Icc a b)
  bracket : ∀ v ∈ Icc a b, N 0 v < M ∧ M < N 120 v
  moment : Continuous (fun x : ℝ × ℝ => F x.1 x.2)

theorem disk_root (h : Disk N F M a b) {v : ℝ} (hv : v ∈ Icc a b) :
    ∃! u, 0 < u ∧ N u v = M := by
  obtain ⟨l,r⟩ := h.bracket v hv
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 120 by norm_num)
    (h.atSpeed v hv).continuousOn (show M ∈ Icc (N 0 v) (N 120 v) from ⟨l.le,r.le⟩)
  have p : 0 < u := lt_of_le_of_ne hu.1 (fun t => l.ne ((congrArg (fun s => N s v) t).trans e))
  exact ⟨u,⟨p,e⟩,fun _ ht => (h.axial v hv).injOn ht.1.le p.le (ht.2.trans e.symm)⟩

theorem disk_curve (h : Disk N F M a b) :
    ∃ U : ℝ → ℝ, (∀ v ∈ Icc a b, 0 < U v ∧ N (U v) v = M) ∧ ContinuousOn U (Icc a b) := by
  classical
  let U := fun v => if hv : v ∈ Icc a b then Classical.choose (disk_root h hv).exists else 0
  have spec : ∀ v ∈ Icc a b, 0 < U v ∧ N (U v) v = M := by
    intro v hv
    simp only [U,dif_pos hv]
    exact Classical.choose_spec (disk_root h hv).exists
  refine ⟨U,spec,?_⟩
  intro v hv
  obtain ⟨hp,he⟩ := spec v hv
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hn : l < 0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hn.trans (spec x hx).1
    have pl := le_of_not_gt hn
    have z : N l v < M := (h.axial v hv pl hp.le hl).trans_eq he
    filter_upwards [self_mem_nhdsWithin,(h.atSupply l v hv).eventually (gt_mem_nhds z)] with x hx e
    obtain ⟨px,ex⟩ := spec x hx
    exact ((h.axial x hx).lt_iff_lt pl px.le).mp (e.trans_eq ex.symm)
  · intro l hl
    have pl := (hp.trans hl).le
    have z : M < N l v := he ▸ h.axial v hv hp.le pl hl
    filter_upwards [self_mem_nhdsWithin,(h.atSupply l v hv).eventually (lt_mem_nhds z)] with x hx e
    obtain ⟨px,ex⟩ := spec x hx
    exact ((h.axial x hx).lt_iff_lt px.le pl).mp (ex.trans_lt e)

theorem coupled_solution (h : Disk N F M a b) (ab : a < b)
    (lo : ∀ u, 0 < u → N u a = M → D < F u a)
    (hi : ∀ u, 0 < u → N u b = M → F u b < D) :
    ∃ v ∈ Ioo a b, ∃ u, 0 < u ∧ N u v = M ∧ F u v = D := by
  obtain ⟨U,spec,c⟩ := disk_curve h
  have cont : ContinuousOn (fun v => F (U v) v) (Icc a b) :=
    h.moment.comp_continuousOn (c.prod continuousOn_id)
  obtain ⟨pa,ea⟩ := spec a (left_mem_Icc.mpr ab.le)
  obtain ⟨pb,eb⟩ := spec b (right_mem_Icc.mpr ab.le)
  obtain ⟨v,hv,e⟩ := bracket_root ab cont (lo _ pa ea) (hi _ pb eb)
  obtain ⟨p,w⟩ := spec v ⟨hv.1.le,hv.2.le⟩
  exact ⟨v,hv,U v,p,w,e⟩

theorem torque_test {L A : ℝ} (balance : M - L = D) :
    (M-A < L ↔ D < A) ∧ (M-A = L ↔ D = A) := by
  constructor <;> constructor <;> intro t <;> linarith
end EnincaVortex.Engine
