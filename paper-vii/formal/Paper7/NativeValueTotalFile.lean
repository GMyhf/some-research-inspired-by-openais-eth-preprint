import Paper7.NativeValueCappedCells
import Paper7.NativeDfsPolynomialFiles

/-! A typed polynomial ordinary file computation extends to an ordinary
polynomial printer on all binary inputs. At the deadline the simulator
emits precisely those output cells whose occupancy track is set. -/
noncomputable section
namespace Paper7.NativeValueOracle.Capped
open NativeDfsControl.Files NativeBinary NativePhysicalSlots.Stream PermissionBareRecordRelation
open WordSimulation.MultiTape UniformTableau CounterCode.Stmt.Emitter Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def address_ (D:Decider) (o:Fin D.k) (b:Fin 2) (n T:Term k):Term (k+1):=
  laneTerm D.q (baseTerm D.q D.k 2 n T (window n T)).up (window n T).up (.inr (o,b)) (T.up.plus index)

def wordAt (D:Decider) (o:Fin D.k) (A e:ℕ) (x:Input):List Bool:=
  let T:=A*(x.1+1)^e
  let s:=run D.machine (D.initial x) T
  (List.range (x.1+T)).flatMap (fun j:ℕ=>if s.tape o j 1 then [s.tape o j 0] else [])

theorem all_inputs (D:Decider) (o:Fin D.k) (A e:ℕ):Prints Fields.bits (wordAt D o A e):=by
  classical
  let src:=Fields.bits
  let ns:=fun x:Input=>fun _:Fin 1=>x.1
  let n:Term 1:=.var 0
  let T:=GlobalParityTrialHeader.budget A e n
  let L:=n.plus T
  let U:=L.plus (.constant 1)
  let dst:=scratch D.q D.k n T
  let F:=program D.machine D.control n T
  let body:Plan 2:=.bit (.read (address_ D o 1 n T)) (.read (address_ D o 0 n T))
  have fields (j:Fin 1):Prints src (fun x=>tally (ns x j)):=
    (copy src).length_.congr (fun _=>congrArg tally List.length_ofFn)
  have start:=frame src (by decide:1≤252) ns src fields (copy src)
  obtain ⟨B,p,f,H,d,clock,got⟩:=physical (by decide:1≤252) F (times L body) U dst
  apply start.raw clock;intro x
  let v:=ns x;let m:=memory (src x);let ram:=rows 0 m (F.rows v)
  have input (j:Fin (n.eval v)):m j.val=x.2 j:=GlobalParityBareModulusData.read_random x.2 j
  have time:T.eval v=A*(x.1+1)^e:=GlobalParityTrialHeader.budget_ A e n v
  have len:L.eval v=x.1+T.eval v:=rfl
  have u:U.eval v=L.eval v+1:=rfl
  apply (got v (src x) (u ▸ Nat.zero_lt_succ _)).trans
  rw [repeat_ _ _ _ _ _ _ (u ▸ Nat.le_succ _)]
  simp only [wordAt,←time,←len]
  apply List.flatMap_congr;intro j hj
  have lt:=List.mem_range.mp hj
  have index_ (b:Fin 2):(address_ D o b n T).eval (extend v j)=
      laneLoc D.q (rowBase (n.eval v) (T.eval v) D.q D.k 2 ((window n T).eval v))
        ((window n T).eval v) (.inr (o,b)) (T.eval v+j):=by
    simp only [address_,lane_value,Term.lifted,base_value,Term.plus,Term.eval,Bin.eval,index_value]
  let s:=run D.machine (D.initial x) (T.eval v)
  have read_ (b:Fin 2):((Rel.read (address_ D o b n T)).holds (extend v j) ram (dst.eval v)) ↔ s.tape o j b=true:=by
    have h:=tape_cell D o b n T v m x.2 input j (by change j<x.1+T.eval v+1;rw [len] at lt;omega)
    change (address_ D o b n T).eval (extend v j)<dst.eval v ∧ ram ((address_ D o b n T).eval (extend v j))=true ↔ _
    rw [index_,show ram _=s.tape o j b from h.2];exact and_iff_right h.1
  change (if (Rel.read (address_ D o 1 n T)).holds (extend v j) ram (dst.eval v) then [decide ((Rel.read (address_ D o 0 n T)).holds (extend v j) ram (dst.eval v))] else [])=_
  rw [show decide ((Rel.read (address_ D o 0 n T)).holds (extend v j) ram (dst.eval v))=s.tape o j 0 from determined _ _ (read_ 0)]
  by_cases present:s.tape o j 1=true
  · rw [if_pos ((read_ 1).mpr present),if_pos present]
  · rw [if_neg (fun h=>present ((read_ 1).mp h)),if_neg present]

theorem collect_source (y:Input) (L:ℕ) (fit:y.1≤L):
    (List.range L).flatMap (fun j:ℕ=>if CircuitLanguages.Relativized.RawWriter.sourceCell y (j:ℤ) 1 then
      [CircuitLanguages.Relativized.RawWriter.sourceCell y (j:ℤ) 0] else [])=Fields.bits y:=by
  let part:=fun j:ℕ=>if CircuitLanguages.Relativized.RawWriter.sourceCell y (j:ℤ) 1 then
      [CircuitLanguages.Relativized.RawWriter.sourceCell y (j:ℤ) 0] else []
  have inside (j:Fin y.1):part j.val=[y.2 j]:=by simp [part,CircuitLanguages.Relativized.RawWriter.sourceCell,j.isLt]
  have outside (j:ℕ) (h:y.1≤j):part j=[]:=by simp [part,CircuitLanguages.Relativized.RawWriter.sourceCell,not_lt.mpr h]
  have split:List.range L=List.range y.1++(List.range (L-y.1)).map (y.1+·):=by
    conv_lhs=>rw [←Nat.add_sub_of_le fit]
    exact List.range_add
  change (List.range L).flatMap part=_
  rw [split,List.flatMap_append,List.flatMap_map]
  have empty:((List.range (L-y.1)).flatMap (fun j=>part (y.1+j)))=[]:=by
    apply List.flatMap_eq_nil_iff.mpr;intro j _;exact outside _ (Nat.le_add_right ..)
  change _++((List.range (L-y.1)).flatMap (fun j=>part (y.1+j)))=_
  rw [empty,List.append_nil,←List.map_coe_finRange,List.flatMap_map]
  change (List.finRange y.1).flatMap (fun j=>part j.val)=_
  rw [funext inside,←List.map_eq_flatMap];exact (List.ofFn_eq_map ..).symm

theorem legal {D:Decider} {o:Fin D.k} {A e:ℕ} {x y:Input}
    (r:Decoder.At D o x y (A*(x.1+1)^e)):wordAt D o A e x=Fields.bits y:=by
  have size:=Decoder.size r
  obtain ⟨t,le,halt,_,cells⟩:=r
  have equal:run D.machine (D.initial x) (A*(x.1+1)^e)=run D.machine (D.initial x) t:=by
    rw [←Nat.add_sub_of_le le,run_add,stopped_padding D _ halt]
  simp only [wordAt,equal,cells];exact collect_source y _ size

theorem totalize {α:Type u} {src out:α→List Bool} (h:Computes src out):Prints src out:=by
  obtain ⟨D,o,A,e,run_⟩:=h
  have trans:Prints src (fun a=>wordAt D o A e (Fields.word (src a))):=by
    simpa only [Function.comp_def,Fields.bits_word] using (all_inputs D o A e).reindex (fun a=>Fields.word (src a))
  apply trans.congr;intro a;obtain ⟨t,ht,r⟩:=run_ a
  exact (legal ⟨t,ht,r.1,r.2.1,r.2.2.1⟩).trans (Fields.bits_word _)

end Paper7.NativeValueOracle.Capped
#print axioms Paper7.NativeValueOracle.Capped.totalize
