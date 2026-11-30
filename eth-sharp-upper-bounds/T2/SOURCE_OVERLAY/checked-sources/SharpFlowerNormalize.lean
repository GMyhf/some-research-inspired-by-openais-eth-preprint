import SharpFlowerNormStep

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure NormInput where
  n : ℕ
  rows : List (Finset (Fin n))
  positive : 0<rows.length

namespace NormInput
def query (x : NormInput) (j : ℕ) (h : j<x.rows.length) : AbsorbQuery :=
  ⟨x.n,x.rows[j],j,x.rows,x.positive⟩

def acc (x : NormInput) : ℕ→List (Finset (Fin x.n))
  | 0=>[]
  | j+1=> if h : j<x.rows.length then
    if (x.query j h).hit x.rows.length then x.acc j else x.rows[j]::x.acc j
    else x.acc j

def live (x : NormInput) (j : ℕ) : Word := normState x.rows (x.rows.drop j) (x.acc j) j

def tick (x : NormInput) (j : ℕ) (h : j<x.rows.length) : NormStep :=
  ⟨x.query j h,x.rows.drop (j+1),x.acc j⟩

theorem tick_eq (x : NormInput) (j : ℕ) (h : j<x.rows.length) :
    (x.tick j h).input=false::x.live j ∧
    (x.tick j h).output=decide (x.rows.length ≤ j+1)::x.live (j+1) := by
  have stop : (x.rows.drop (j+1)).isEmpty = decide (x.rows.length ≤ j+1) := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
  constructor
  · unfold tick NormStep.input live query
    rw [List.drop_eq_getElem_cons h]
  · unfold tick NormStep.output NormStep.new live
    rw [stop]
    simp only [acc,dif_pos h,query]
theorem retained (x : NormInput) (C : Finset (Fin x.n)) (j : ℕ) (hj : j≤x.rows.length) :
    C∈x.acc j ↔ ∃ (i : ℕ) (hi:i<x.rows.length), i<j ∧ x.rows[i]=C ∧
      (x.query i hi).hit x.rows.length=false := by
  classical
  induction j with
  | zero => simp [acc]
  | succ j ih =>
    have h : j<x.rows.length := by omega
    have old := ih (by omega)
    simp only [acc,dif_pos h]
    by_cases dead : (x.query j h).hit x.rows.length=true
    · rw [if_pos dead,old]
      constructor
      · rintro ⟨i,hi,small,e,live⟩
        exact ⟨i,hi,by omega,e,live⟩
      · rintro ⟨i,hi,small,e,live⟩
        have ne : i≠j := by
          intro eq
          subst i
          rw [dead] at live
          contradiction
        exact ⟨i,hi,by omega,e,live⟩
    · rw [if_neg dead,List.mem_cons,old]
      constructor
      · rintro (eq | ⟨i,hi,small,e,live⟩)
        · exact ⟨j,h,by omega,eq.symm,Bool.eq_false_iff.mpr dead⟩
        · exact ⟨i,hi,by omega,e,live⟩
      · rintro ⟨i,hi,small,e,live⟩
        by_cases eq:i=j
        · subst i
          exact Or.inl e.symm
        · exact Or.inr ⟨i,hi,by omega,e,live⟩

theorem exact_minimal (x : NormInput) (C : Finset (Fin x.n)) :
    C∈x.acc x.rows.length ↔ C∈x.rows ∧ ∀ D∈x.rows, ¬D ⊂ C := by
  rw [x.retained C _ le_rfl,←retained_minimal]
  classical
  constructor
  · rintro ⟨j,hj,_,eq,hit⟩
    refine ⟨j,hj,eq,?_⟩
    intro i hi test
    have no := Bool.eq_false_iff.mp hit
    apply no
    unfold AbsorbQuery.hit
    apply decide_eq_true
    exact ⟨i,hi,hi,test⟩
  · rintro ⟨j,hj,eq,all_⟩
    refine ⟨j,hj,hj,eq,?_⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    change decide ((x.query j hj).found x.rows.length)=true at yes
    obtain ⟨i,hi,_,test⟩ := of_decide_eq_true yes
    exact all_ i hi test
theorem nodup_acc (x : NormInput) (j : ℕ) (hj:j≤x.rows.length) : (x.acc j).Nodup := by
  classical
  induction j with
  | zero => simp [acc]
  | succ j ih =>
    have h : j<x.rows.length := by omega
    have old := ih (by omega)
    simp only [acc,dif_pos h]
    by_cases dead : (x.query j h).hit x.rows.length=true
    · rw [if_pos dead]
      exact old
    · rw [if_neg dead,List.nodup_cons]
      refine ⟨?_,old⟩
      intro mem
      obtain ⟨i,hi,small,eq,_⟩ := (x.retained _ j (by omega)).mp mem
      apply dead
      unfold AbsorbQuery.hit
      apply decide_eq_true
      refine ⟨i,hi,hi,?_⟩
      apply (obstruction _).mpr
      exact Or.inr ⟨eq,small⟩
end NormInput

/-- A real nested ordinary scan over every candidate and the original
row list. The inner decision removes strict supersets and removes an
equal occurrence only if an earlier original occurrence exists. -/
theorem actual_normalize :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ K e : ℕ, ∃ T W : NormInput→ℕ→ℕ,
      ∀ x : NormInput,
      let fixed := K*((x.live 0).length+(x.live x.rows.length).length+1)^e
      ∃ t≤fixed+spent x.live (T x) x.rows.length,
        FileCall.Returns Z o (Fields.word (x.live 0)) (Fields.word (x.live x.rows.length)) t
          (max fixed (spaceAt x.live (W x) x.rows.length)) := by
  classical
  obtain ⟨D,d,C,c,A,a,K,e,go⟩ := actual_norm_step
  obtain ⟨Z,o,L,s,loop_⟩ := original D d
  let over (z : NormStep) := C*(z.input.length+(z.q.live z.q.rows.length).length+1)^c
  let fixed (z : NormStep) := K*((z.q.live 0).length+(z.q.live z.q.rows.length).length+1)^e
  let pay (z : NormStep) (i : ℕ) := A*((false::z.q.live i).length+1)^a
  let cost (z : NormStep) := over z+fixed z+spent z.q.live (pay z) z.q.rows.length
  let radius (z : NormStep) := over z+max (fixed z) (spaceAt z.q.live (pay z) z.q.rows.length)
  refine ⟨Z,o,L,s,
    fun x j=>if h:j<x.rows.length then cost (x.tick j h) else 0,
    fun x j=>if h:j<x.rows.length then radius (x.tick j h) else 0,?_⟩
  intro x
  let n := x.rows.length
  have one (j : ℕ) (h:j<n) : ∃ t≤cost (x.tick j h),
      FileCall.Returns D d (Fields.word (false::x.live j))
        (Fields.word (decide (n≤j+1)::x.live (j+1))) t (radius (x.tick j h)) := by
    obtain ⟨t,ht,ret⟩ := go (x.tick j h)
    change FileCall.Returns D d (Fields.word (x.tick j h).input) (Fields.word (x.tick j h).output) t (radius (x.tick j h)) at ret
    rw [(x.tick_eq j h).1,(x.tick_eq j h).2] at ret
    exact ⟨t,ht,ret⟩
  let times j := if h:j<n then (one j h).choose else 0
  let radii j := if h:j<n then radius (x.tick j h) else 0
  have r : Runs D d n x.live times radii (fun j=>decide (n≤j)) := by
    refine ⟨by simp [n,x.positive.ne'],by simp,?_⟩
    intro j h
    exact ⟨by simp [Nat.not_le_of_lt h],by simpa only [times,radii,dif_pos h] using (one j h).choose_spec.2⟩
  obtain ⟨t,ht,ret⟩ := loop_ n x.live times radii _ r
  refine ⟨t,ht.trans (Nat.add_le_add_left (ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j h=>?_)) _),ret⟩
  have hh : j<x.rows.length := h
  simpa only [times,dif_pos h,dif_pos hh] using (one j h).choose_spec.1

#print axioms actual_normalize
end ETHSharpOuter.SparseDfs.Flower




