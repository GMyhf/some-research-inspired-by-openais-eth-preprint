import Paper7.NormalBarrierQuotientBasis

/-! Actual pivot probes and materialized binary-row additions while
building the frequency basis. Every intermediate basis has at most k
records even if the observed spectrum has 2^k frequencies. -/

namespace Paper7.NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier

def seek (q : Row k) : List (Fin k) → Option (Fin k) × ℕ
  | [] => (none,0)
  | i::is => if entry q i=0 then let r := seek q is; (r.1,r.2+1) else (some i,1)

theorem seek_exact (q : Row k) (is : List (Fin k)) :
    (seek q is).1=is.find? (fun i => entry q i≠0) ∧ (seek q is).2≤ is.length := by
  induction is with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i is ih => by_cases h : entry q i=0 <;> simp [seek,h,ih.1]; omega

def insertWork (q : Row k) : List (Item k) → List (Item k) × ℕ
  | [] =>
    let p := seek q (List.finRange k)
    (match p.1 with | none => [] | some i => [(i,q)],p.2)
  | a::as =>
    if entry q a.1=0 then
      let r := insertWork q as
      (a::r.1,1+r.2)
    else
      let r := insertWork (addRow q a.2) as
      (a::r.1,1+3*k+r.2)

theorem insertWork_exact (q : Row k) (as : List (Item k)) :
    (insertWork q as).1=insertRow q as ∧ (insertWork q as).2≤as.length*(1+3*k)+k := by
  induction as generalizing q with
  | nil =>
    obtain ⟨eq,cap⟩ := seek_exact q (List.finRange k)
    have pick : (seek q (List.finRange k)).1=findPivot q := eq
    refine ⟨?_,by simpa [insertWork] using cap⟩
    simp only [insertWork,insertRow,pick]
    cases findPivot q <;> rfl
  | cons a as ih =>
    by_cases z : entry q a.1=0
    · obtain ⟨eq,cap⟩ := ih q
      simp only [insertWork,insertRow,z,if_true,clear,eq,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨trivial,by omega⟩
    · obtain ⟨eq,cap⟩ := ih (addRow q a.2)
      simp only [insertWork,insertRow,z,if_false,clear,eq,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨trivial,by omega⟩

def buildWork : List (Row k) → List (Item k) × ℕ
  | [] => ([],0)
  | q::qs =>
    let tail := buildWork qs
    let here := insertWork q tail.1
    (here.1,tail.2+here.2)

theorem buildWork_exact (qs : List (Row k)) :
    (buildWork qs).1=build qs ∧ (buildWork qs).2≤qs.length*(k*(1+3*k)+k) := by
  induction qs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons q qs ih =>
    obtain ⟨eq,cost⟩ := insertWork_exact q (build qs)
    have short := Nat.mul_le_mul_right (1+3*k) (length_le _ (build_ordered qs))
    simp only [buildWork,build,ih.1,eq,List.length_cons,Nat.add_mul,one_mul]
    exact ⟨trivial,by have := ih.2; omega⟩

end Paper7.NormalBarrier.QuotientRecovery.BinaryBasis

#print axioms Paper7.NormalBarrier.QuotientRecovery.BinaryBasis.buildWork_exact
