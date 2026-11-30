import Paper7.GlobalParityPhysicalCandidate
import Paper7.GlobalParityModulusFirst

/-! Every supplied monic candidate at its original contiguous address is
checked on a fresh bounded scratch interval. The resulting bit table and
its chronological first positive location are obtained from the same run. -/
namespace Paper7.GlobalParityPhysicalModulusTrials
open GlobalParityModulusSelection GlobalParityModulusFirst GlobalParityModulusPowerStep GlobalParityExactDegree
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation PermissionBarePhysicalField
open scoped Classical

def charge (m : ℕ) := (GlobalParityPhysicalGcdTest.offset m+1)*m
def chargeT (w : Term k) := (GlobalParityPhysicalCandidate.mark w (.constant 0)).plus (.constant 1)
def position (w root i : Term k) := root.plus ((chargeT w).times i)
def indicator (w root i : Term k) := GlobalParityPhysicalCandidate.mark w (position w root i)
def sourceAt (w a i : Term k) := a.plus (w.times i)

theorem pos_value (w root i : Term k) (env : Fin k→ℕ) :
    (position w root i).eval env=root.eval env+(charge (w.eval env)+1)*i.eval env := by
  change _+((chargeT w).times i).eval env=_;rw [Term.times_value]
  change _+((GlobalParityPhysicalCandidate.slot w (.constant 0) w).eval env+1)*_=_
  rw [GlobalParityPhysicalCandidate.at_];simp only [Term.eval,Nat.zero_add,charge]

theorem flag_value (w root i : Term k) (env : Fin k→ℕ) :
    (indicator w root i).eval env=(position w root i).eval env+charge (w.eval env) :=
  GlobalParityPhysicalCandidate.at_ ..

theorem source_value (w a i : Term k) (env : Fin k→ℕ) :
    (sourceAt w a i).eval env=a.eval env+w.eval env*i.eval env := by change _+(w.times i).eval env=_;rw [Term.times_value]

def body (w a root : Term k) : Family (k+1) := GlobalParityPhysicalCandidate.code w.up (sourceAt w.up a.up index) (position w.up root.up index)
def allCandidates (w a root count : Term k) := Family.each count (body w a root)

def addr (m root j : ℕ) := root+(charge m+1)*j

theorem all_flags (w a root count : Term k) (env : Fin k→ℕ) (m : ℤ→Bool) (words : Fin R→Bits (n+1))
    (W : w.eval env=n+1) (size : count.eval env=R) (pos : 1<n+1) (room : a.eval env+(n+1)*R≤root.eval env)
    (raw : ∀i:Fin R,Encodes m (a.eval env+(n+1)*i.val) (coeffRow (words i))) :
    let out:=rows 0 m ((allCandidates w a root count).rows env)
    agree (root.eval env) out m ∧ ∀i:Fin R,out (addr (n+1) (root.eval env) i.val+charge (n+1):ℕ)=true ↔ Irreducible (modulus (words i)) := by
  let h:=n+1;let base:=root.eval env
  let inv:=fun j (z:ℤ→Bool)=>agree base z m ∧ ∀i:Fin R,i.val<j→(z (addr h base i.val+charge h:ℕ)=true ↔ Irreducible (modulus (words i)))
  have init : inv 0 m := ⟨fun _ _=>rfl,fun _ hi=>False.elim (by omega)⟩
  have step_ (j:ℕ) (hj:j<count.eval env) (z:ℤ→Bool) (old:inv j z) : inv (j+1) (rows 0 z ((body w a root).rows (extend env j))) := by
    let i:Fin R:=⟨j,size ▸ hj⟩;let t:=extend env j
    let dest:=position w.up root.up (index:Term (k+1));let src:=sourceAt w.up a.up (index:Term (k+1))
    have wt:w.up.eval t=h := (Term.lifted ..).trans W
    have loc:dest.eval t=addr h base j := by simp only [dest,addr,base,h,t,pos_value,Term.lifted,index_value,W]
    have sa:src.eval t=a.eval env+h*j := by rw [source_value,wt,Term.lifted,index_value]
    have lower:base≤addr h base j := Nat.le_add_right ..
    have fit : a.eval env+h*j+h≤base := by
      have used:=Nat.mul_le_mul_left h i.isLt;rw [Nat.mul_succ] at used
      change h*j+h≤h*R at used;exact (Nat.add_assoc ..).le.trans (Nat.add_le_add_left used _ |>.trans room)
    have result:=GlobalParityPhysicalCandidate.tested w.up src dest t z (coeffRow (words i)) wt pos
      (by rw [sa,loc];exact fit.trans lower) (by rw [sa];exact keepWord old.1 fit (raw i))
    have last:(GlobalParityPhysicalCandidate.mark w.up dest).eval t=addr h base j+charge h := by rw [GlobalParityPhysicalCandidate.mark,GlobalParityPhysicalCandidate.at_,wt,loc];rfl
    rw [last,loc] at result
    refine ⟨fun q hi=>(result.1 q (hi.trans_le lower)).trans (old.1 q hi),?_⟩;intro p hp
    by_cases eq:p.val=j
    · have same : p=i := Fin.ext eq;subst p;exact result.2
    · have less:p.val<j := by omega
      have bound:=Nat.mul_le_mul_left (charge h+1) less;rw [Nat.mul_succ] at bound
      have gap:addr h base p.val+charge h<addr h base j := by unfold addr;omega
      exact (congrArg (·=true) (result.1 _ gap)).to_iff.trans (old.2 p less)
  have all_:=NativeGraphCounter.folded (body w a root) count env m inv init step_
  exact ⟨all_.1,fun i=>all_.2 i (by rw [size];exact i.isLt)⟩

def valid (w root j : Term k) : Rel k := .read (indicator w root j)
def first (w root j : Term k) : Rel k := .and (valid w root j) (.not (.ex j (valid w.up root.up index)))

theorem address_lt (h base R i : ℕ) (hi : i<R) : addr h base i+charge h<addr h base R := by
  have bound:=Nat.mul_le_mul_left (charge h+1) hi;rw [Nat.mul_succ] at bound;unfold addr;omega

theorem valid_iff (w root j : Term k) (env : Fin k→ℕ) (m : ℤ→Bool) (words : Fin R→Bits (n+1)) (H : ℕ) (i : Fin R)
    (W:w.eval env=n+1) (J:j.eval env=i.val) (fit:addr (n+1) (root.eval env) R≤H)
    (flags:∀p:Fin R,m (addr (n+1) (root.eval env) p.val+charge (n+1):ℕ)=true ↔ Irreducible (modulus (words p))) :
    (valid w root j).holds env m H ↔ Irreducible (modulus (words i)) := by
  have loc:(indicator w root j).eval env=addr (n+1) (root.eval env) i.val+charge (n+1) := by rw [flag_value,pos_value,W,J];rfl
  change (indicator w root j).eval env<H ∧ _ ↔ _
  rw [loc,show (addr (n+1) (root.eval env) i.val+charge (n+1)<H) = True from eq_true ((address_lt _ _ _ _ i.isLt).trans_le fit),true_and];exact flags i

theorem first_iff (w root j : Term k) (env : Fin k→ℕ) (m : ℤ→Bool) (words : Fin R→Bits (n+1)) (H : ℕ) (i : Fin R)
    (W:w.eval env=n+1) (J:j.eval env=i.val) (fit:addr (n+1) (root.eval env) R≤H)
    (flags:∀p:Fin R,m (addr (n+1) (root.eval env) p.val+charge (n+1):ℕ)=true ↔ Irreducible (modulus (words p))) :
    (first w root j).holds env m H ↔ First words i := by
  change (valid w root j).holds env m H ∧ ¬(∃ l<j.eval env,(valid w.up root.up index).holds (extend env l) m H) ↔ _
  rw [valid_iff w root j env m words H i W J fit flags,J]
  apply and_congr_right;intro _
  have small (p : Fin R) : (valid w.up root.up index).holds (extend env p.val) m H ↔ Irreducible (modulus (words p)) :=
    valid_iff _ _ _ _ _ words H p ((Term.lifted ..).trans W) (index_value ..) (by rw [Term.lifted];exact fit)
      (by rw [Term.lifted];exact flags)
  exact ⟨fun denied p less irr=>denied ⟨p.val,less,(small p).mpr irr⟩,fun denied ⟨l,hl,yes⟩=>
    denied ⟨l,hl.trans i.isLt⟩ hl ((small ⟨l,hl.trans i.isLt⟩).mp yes)⟩

#print axioms all_flags
#print axioms first_iff
end Paper7.GlobalParityPhysicalModulusTrials
