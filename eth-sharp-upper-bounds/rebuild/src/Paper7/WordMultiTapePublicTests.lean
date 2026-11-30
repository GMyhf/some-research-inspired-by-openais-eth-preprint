import Paper7.WordMultiTapeCountedPrinter
import Paper7.WordMultiTapeRowTemplate

/-! Bounded arithmetic tests are compiled to finite public counter
programs. A quantified test counts the real successful inner branches
instead of taking a noncomputable decision as a control instruction. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
namespace Public
inductive Test : ℕ→Type where
  | eq (x y : Term k):Test k
  | neg (a : Test k):Test k
  | both (a b : Test k):Test k
  | some_ (n : Term k) (a : Test (k+1)):Test k

def Test.holds : {k : ℕ}→Test k→(Fin k→ℕ)→Prop
  | _,.eq x y,v=>x.eval v=y.eval v
  | _,.neg a,v=>¬a.holds v
  | _,.both a b,v=>a.holds v ∧ b.holds v
  | _,.some_ n a,v=>∃i<n.eval v,a.holds (extend v i)

def Test.scan : {k : ℕ}→Test k→Printer Unit k
  | _,.eq x y=>ifEq x y (letter ()) empty
  | _,.neg a=>Counted.ifEmpty a.scan (letter ()) empty
  | _,.both a b=>Counted.ifEmpty a.scan empty b.scan
  | _,.some_ n a=>forBound n a.scan

theorem Test.scanned (t : Test k) (v : Fin k→ℕ):t.scan.text v≠[]↔t.holds v:=by
  induction t with
  | eq x y=>rw [scan,eq_test];by_cases e:x.eval v=y.eval v <;>simp [e,letter,empty,holds]
  | neg a ih=>
    rw [scan,Counted.empty_test];by_cases e:a.scan.text v=[]
    · rw [if_pos e];exact ⟨fun _ a_=>((ih v).mpr a_) e,fun _=>by change ([()] : List Unit)≠[];decide⟩
    · simp only [if_neg e,empty,ne_self_iff_false,holds,false_iff,not_not]
      exact (ih v).mp e
  | both a b ia ib=>
    rw [scan,Counted.empty_test];by_cases e:a.scan.text v=[]
    · simp only [e,if_true,empty,ne_self_iff_false,holds,false_iff,not_and];exact fun a_=>False.elim (((ia v).mpr a_) e)
    · simp only [if_neg e,holds,(ia v).mp e,true_and];exact ib v
  | some_ n a ih=>
    rw [scan,repeated];change (List.flatMap _ (List.range _))≠[]↔∃i<n.eval v,_
    constructor
    · intro h;by_contra! missing;apply h
      apply List.flatMap_eq_nil_iff.mpr
      intro j hj;by_contra nz;exact missing j (List.mem_range.mp hj) ((ih _).mp nz)
    · rintro ⟨j,hj,good⟩ e
      exact (ih _).mpr good ((List.flatMap_eq_nil_iff.mp e) j (List.mem_range.mpr hj))

def Test.select (t : Test k) (yes no : Printer Z k):=Counted.ifEmpty t.scan no yes
theorem Test.selected (t : Test k) (yes no : Printer Z k) (v : Fin k→ℕ) [Decidable (t.holds v)]:
    (t.select yes no).text v=if t.holds v then yes.text v else no.text v:=by
  rw [select,Counted.empty_test];by_cases h:t.holds v
  · rw [if_neg ((t.scanned v).mpr h),if_pos h]
  · rw [if_pos (by by_contra hn;exact h ((t.scanned v).mp hn)),if_neg h]

def index {k : ℕ}:Term (k+1):=.var (Fin.last k)
theorem index_value (v : Fin k→ℕ) (j : ℕ):index.eval (extend v j)=j:=by simp [index,Term.eval,extend]
def divides (h x : Term k):Test k:=.some_ (x.plus (.constant 1)) (.eq (h.up.times index) x.up)
theorem divided (h x : Term k) (v : Fin k→ℕ):(divides h x).holds v↔h.eval v∣x.eval v:=by
  simp only [divides,Test.holds,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,index_value]
  constructor
  · rintro ⟨j,_,eq⟩;exact ⟨j,eq.symm⟩
  · rintro ⟨j,eq⟩
    by_cases zero:h.eval v=0
    · refine ⟨0,by omega,?_⟩;simp_all
    · have jle:j≤h.eval v*j:=by simpa using Nat.mul_le_mul_right j (show 1≤h.eval v by omega)
      exact ⟨j,by omega,eq.symm⟩

end Public
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Public.Test.scanned
