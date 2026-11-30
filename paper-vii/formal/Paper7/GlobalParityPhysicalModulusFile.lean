import Paper7.GlobalParityPhysicalModulusTrials
import Paper7.NativeDfsRawFiles
import Paper7.NativePhysicalStreamBytes

/-! A single ordinary transducer returns the low coefficient word of its first
irreducible input candidate. It returns the empty word on total failure. -/
namespace Paper7.GlobalParityPhysicalModulusFile
open GlobalParityPhysicalModulusTrials GlobalParityModulusSelection GlobalParityModulusPowerStep GlobalParityExactDegree
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier.RankReduction.Tape NativeDfsControl.Files NativePhysicalSlots.Stream PermissionBareRecordRelation PermissionBarePhysicalField
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def output (words : Fin r→Bits (n+1)) : List Bool :=
  match (select words).hit with
  | none => []
  | some i => RawTape.bits (coeffRow (words i.rev))

def W : Term 2 := .var 0
def R : Term 2 := .var 1
def A : Term 2 := .constant 0
def root : Term 2 := W.times R
def cap : Term 2 := position W root R
def limit : Term 2 := (W.plus R).plus (.constant 1)
def eligible : Rel 3 := .and (.pure_ (less index R.up)) (first W.up root.up index)
def outputBody : Plan 3 := interval (sourceAt W.up A.up index) W.up
def plan : Plan 2 := select_ eligible outputBody
def pre : Family 2 := allCandidates W A root R
def dims (h r : ℕ) : Fin 2→ℕ := ![h,r]

theorem emitted (n r : ℕ) (words : Fin r→Bits (n+1)) (raw : List Bool) (positive : 1<n+1)
    (given : ∀p:Fin r,Encodes (memory raw) ((n+1)*p.val) (coeffRow (words p))) :
    let env:=dims (n+1) r;let m:=rows 0 (memory raw) (pre.rows env)
    text_ (limit.eval env) m (cap.eval env) plan env=output words := by
  let w:=n+1;let env:=dims w r;let m:=rows 0 (memory raw) (pre.rows env)
  have W_ : W.eval env=w := rfl; have R_ : R.eval env=r := rfl
  have rt : root.eval env=w*r := Term.times_value ..
  have c : cap.eval env=addr w (root.eval env) r := pos_value ..
  have u : limit.eval env=w+r+1 := rfl
  have flags:=all_flags W A root R env (memory raw) words W_ R_ positive
    (by change 0+w*r≤_;rw [rt,Nat.zero_add]) (fun i=>by change Encodes _ (0+w*i.val) _;rw [Nat.zero_add];exact given i)
  have flag (i:Fin r) : m (addr w (root.eval env) i.val+charge w:ℕ)=true ↔ Irreducible (modulus (words i)) := flags.2 i
  have cond (i:ℕ) : eligible.holds (extend env i) m (cap.eval env) ↔ ∃p:Fin r,p.val=i ∧ (select words).hit=some p.rev := by
    change (less index R.up).holds (extend env i) ∧ _ ↔ _
    rw [less_,Term.lifted,index_value,R_]
    by_cases hi:i<r
    · let p:Fin r:=⟨i,hi⟩
      have exact_:=GlobalParityPhysicalModulusTrials.first_iff W.up root.up index (extend env i) m words (cap.eval env) p
        ((Term.lifted ..).trans W_) (index_value ..) (by rw [Term.lifted,c]) (by rw [Term.lifted];exact flag)
      rw [exact_,←GlobalParityModulusFirst.first_iff]
      exact ⟨fun h=>⟨p,rfl,h.2⟩,fun ⟨q,eq,hit⟩=>⟨hi,(show q=p from Fin.ext eq) ▸ hit⟩⟩
    · exact ⟨fun h=>False.elim (hi h.1),fun ⟨p,eq,_⟩=>False.elim (hi (eq ▸ p.isLt))⟩
  change text_ (limit.eval env) m (cap.eval env) plan env=output words
  cases choose_ : (select words).hit with
  | none =>
    rw [output,choose_];apply List.flatMap_eq_nil_iff.mpr;intro i _
    change (if eligible.holds (extend env i) m (cap.eval env) then _ else [])=[]
    apply if_neg;rintro yes;obtain ⟨_,_,impossible⟩:=(cond i).mp yes;rw [choose_] at impossible;contradiction
  | some i =>
    let p:=i.rev
    have psmall : p.val<limit.eval env := by rw [u];have := p.isLt;omega
    have selectOne (j:ℕ) (_:j<limit.eval env) : eligible.holds (extend env j) m (cap.eval env) ↔ j=p.val := by
      rw [cond];constructor
      · rintro ⟨q,eq,hit⟩;rw [choose_] at hit
        have same:q=p := by rw [show p=i.rev from rfl,Option.some.inj hit,Fin.rev_rev]
        exact eq.symm.trans (congrArg Fin.val same)
      · rintro rfl;exact ⟨p,rfl,by simpa [p] using choose_⟩
    rw [plan,selected_ _ _ _ _ _ _ _ psmall selectOne,output,choose_]
    have pos : (sourceAt W.up A.up index).eval (extend env p.val)=w*p.val := by
      rw [GlobalParityPhysicalModulusTrials.source_value,Term.lifted,Term.lifted,index_value,W_];exact Nat.zero_add _
    have wt : W.up.eval (extend env p.val)=w := Term.lifted ..
    have fit : w*p.val+w≤root.eval env := by have z:=Nat.mul_le_mul_left w p.isLt;rw [Nat.mul_succ] at z;rw [rt];exact z
    have lower : root.eval env≤cap.eval env := by rw [c];exact Nat.le_add_right ..
    have block := interval_ (sourceAt W.up A.up index) W.up (limit.eval env) (extend env p.val) m (cap.eval env)
      (by rw [wt,u];omega) (by rw [pos,wt];exact fit.trans lower)
    rw [pos,wt] at block
    apply block.trans
    change view m (w*p.val) w=RawTape.bits (coeffRow (words p))
    rw [view_ofFn];apply congrArg List.ofFn;funext j
    exact (keepWord flags.1 fit (given p)) j

/-- Actual file input has only a standard numeric parameter frame and the raw
bits; the candidate words serve as the interpretation of its contiguous bytes. -/
theorem printed {T : Type} (s : T→Word) (n r : T→ℕ) (words : ∀t,Fin (r t)→Bits (n t+1)) (raw : T→Word)
    (positive : ∀t,1<n t+1) (width : Prints s (fun t=>tally (n t+1))) (size : Prints s (fun t=>tally (r t)))
    (bytes : Prints s raw) (given : ∀t (p:Fin (r t)),Encodes (memory (raw t)) ((n t+1)*p.val) (coeffRow (words t p))) :
    Prints s (fun t=>output (words t)) := by
  let ns:=fun t=>dims (n t+1) (r t)
  have heads (i:Fin 2) : Prints s (fun t=>tally (ns t i)) := by fin_cases i <;>first | exact width | exact size
  have framed:=frame s (by decide:2≤252) ns raw heads bytes
  obtain ⟨D,o,f,C,e,clock,go⟩:=NativePhysicalSlots.Stream.physical (by decide:2≤252) pre plan limit cap
  apply framed.raw clock;intro t
  exact (go (ns t) (raw t) (show 0<n t+1+r t+1 by omega)).trans (emitted _ _ _ _ (positive t) (given t))

#print axioms printed
end Paper7.GlobalParityPhysicalModulusFile
