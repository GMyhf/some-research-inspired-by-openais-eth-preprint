import Paper7.CircuitLanguageSparseRecordDigits
import Paper7.CircuitLanguageCounterPlacement
import Paper7.CircuitSparseWords

/-! Reusable serialization of the complete source query into the
actual batch-solver format, including each unary header, all three
input-dependent-width binary fields and the record terminator. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStream
open Relativized Counter ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

abbrev Params:=Fin 6→ℕ
abbrev Wide:=Store Bool 18
def params (n d q p r t : ℕ) : Params:=![n,d,q,p,r,t]
def addr (i : Fin 6) := Fin.natAdd 12 i
def top (g : Params) (out : Word) : Wide:=⟨fun j=>if h:12≤j.val then g ⟨j.val-12,by have:=j.isLt;omega⟩ else 0,out⟩
def layout {r : ℕ} (h : r≤18) := WordSimulation.MultiTape.Placement.Layout.prefix h
def host {r : ℕ} (h : r≤18) (g : Params) (s : Store Bool r) := Placement.fill (layout h) (top g s.out).reg s

theorem cell (g : Params) (out : Word) (i : Fin 6) : (top g out).reg (addr i)=g i := by
  simp [top,addr,Fin.natAdd]
theorem separate (i : Fin 6) (j : Fin 18) (local_ : j.val<12) : addr i≠j := by
  intro eq;have same:=congrArg Fin.val eq;change 12+i.val=j.val at same;omega

def loaded (g : Params) (v : ℕ) (out : Word) := (top g out).set 6 v
theorem field_host (g : Params) (v : ℕ) (out : Word) :
    host (by decide : 10≤18) g (GatePrinter.slot v 0 0 out)=loaded g v out := by
  ext i
  · fin_cases i <;>rfl
  · rfl
def number (i : Fin 6) : Stmt Bool 18:=(copyAdd (addr i) 6 5).seq
  ((Placement.rename (layout (by decide : 10≤18)) ResidueDigits.digits).seq (clear 6))
def numberFee (v : ℕ) := 7*v+2+(ResidueDigits.price v+(2*v+1))

theorem number_run (g : Params) (i : Fin 6) (out : Word) :
    ∃t≤numberFee (g i),Does (number i) (top g out) t (top g (out++Scratch.Map.pairs (Fields.natField (g i)))) := by
  let v:=g i
  let o:=out++Scratch.Map.pairs (Fields.natField v)
  have f:=copied (top g out) (addr i) 6 5 (separate _ _ (by decide)) (separate _ _ (by decide)) (by decide) rfl
  rw [cell,show (top g out).reg 6=0 from rfl,Nat.zero_add] at f
  obtain ⟨t,le,raw⟩:=ResidueDigits.field v out
  have field:=Placement.exact raw (layout (by decide : 10≤18)) (top g out).reg
  change Does _ (host _ g _) t (host _ g _) at field
  rw [field_host,field_host] at field
  have y:=cleared (loaded g v o) (6:Fin 18)
  have eq : (loaded g v o).set 6 0=top g o:=by
    ext j
    · by_cases same:j=6
      · subst j;rfl
      · simp [loaded,Store.set,update,same]
    · rfl
  rw [eq] at y
  refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_right le _) _,Does.seq f (Does.seq field y)⟩

def lengthHeader (i : Fin 6) : Stmt Bool 18:=ResidueDigits.tagged ((emitKept (addr i) 4 5 true).seq (.emit false))
def lengthFee (v : ℕ) := 2*(10*v+3+1)
theorem length_run (g : Params) (i : Fin 6) (out : Word) :
    ∃t≤lengthFee (g i),Does (lengthHeader i) (top g out) t (top g (out++Scratch.Map.pairs (Fields.unary (g i)))) := by
  let s:=top g []
  have a:=kept s (addr i) 4 5 true (separate _ _ (by decide)) (separate _ _ (by decide)) (by decide) rfl rfl
  change Does _ _ (10*(top g []).reg (addr i)+3) {s with out:=[]++List.replicate ((top g []).reg (addr i)) true} at a
  rw [cell,List.nil_append] at a
  have b:=Does.emit {s with out:=List.replicate (g i) true} false
  obtain ⟨t,le,path⟩:=ResidueDigits.translated (Does.seq a b) out
  refine ⟨t,le,?_⟩
  simpa [lengthHeader,ResidueDigits.rep,s,top,Scratch.Map.pairs,Fields.unary] using path

def record : Stmt Bool 18 := (lengthHeader 1).seq ((number 0).seq ((number 3).seq ((number 4).seq (.emit false))))
def packet (g : Params):=Scratch.Map.record (Sparse.Question.mk (g 1) (g 0) (g 3) (g 4)).write
def cost (g : Params):=lengthFee (g 1)+(numberFee (g 0)+(numberFee (g 3)+(numberFee (g 4)+1)))
theorem rendered (g : Params) (out : Word) :
    ∃t≤cost g,Does record (top g out) t (top g (out++packet g)) := by
  let part (i : Fin 6):=Scratch.Map.pairs (Fields.natField (g i))
  let a:=out++Scratch.Map.pairs (Fields.unary (g 1))
  obtain ⟨t,h,f⟩:=length_run g 1 out
  obtain ⟨u,j,b⟩:=number_run g 0 a
  obtain ⟨v,k,c⟩:=number_run g 3 (a++part 0)
  obtain ⟨w,l,e⟩:=number_run g 4 ((a++part 0)++part 3)
  have end_:=Does.emit (top g (((a++part 0)++part 3)++part 4)) false
  have all_:=Does.seq f (Does.seq b (Does.seq c (Does.seq e end_)))
  refine ⟨_,Nat.add_le_add h (Nat.add_le_add j (Nat.add_le_add k (Nat.add_le_add_right l 1))),?_⟩
  simpa only [record,top,a,part,packet,Scratch.Map.record,Sparse.Question.write,Scratch.Map.pairs,List.flatMap_append,List.append_assoc] using all_
end Paper7.CircuitLanguages.Preparation.PrimeStream
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.rendered
