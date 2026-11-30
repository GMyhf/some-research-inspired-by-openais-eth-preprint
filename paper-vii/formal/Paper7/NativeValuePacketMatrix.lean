import Paper7.NativeValueCreatedCoordinate
import Paper7.NativeValueRawRetarget
import Paper7.NativeValueMenuLoop

/-! From one packet file (with no coordinate-specific data), rewrite
its two address fields, then enumerate all creation-residue questions
in the original jet-major order. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1200000

def Request.file (a:Request):Files.Word:=a.source 0 0
def Request.count (a:Request):ℕ:=a.b.ell*(a.b.n+1)
def Request.row (a:Request) (j:ℕ):ℕ:=j/(a.b.n+1)
def Request.col (a:Request) (j:ℕ):ℕ:=j%(a.b.n+1)
def Request.cards (C e:ℕ) (a:Request) (j:ℕ):List Files.Word:=
  queries (a.b.query C e (a.row j) (a.col j)) a.b.p a.w
def Request.questions (C e:ℕ) (a:Request):List Files.Word:=(List.range a.count).flatMap (a.cards C e)

theorem initial_raw:Prints Request.file (fun a=>Fields.bits (a.b.raw 0 0)):=(copy Request.file).second

theorem initial_field (i:Fin 13):Prints Request.file (fun a=>tally (a.b.dims 0 0 i)):=
  initial_raw.then_ (raw_field (fun a:Request=>a.b.dims 0 0) (fun a=>a.b.payload) (by decide:13≤252) i)

theorem count_field:Prints Request.file (fun a=>tally a.count):=by
  apply (initial_raw.then_ (rawTerm (by decide:13≤252) (fun a:Request=>a.b.dims 0 0) (fun a=>a.b.payload)
    ((Term.var 1).times ((Term.var 2).plus (.constant 1))))).congr
  intro a; rw [Term.times_value];rfl

abbrev Position:=Σa:Request,Fin a.count
def Position.file (v:Position):Files.Word:=pair v.1.file (tally v.2.val)

theorem retarget_value (b:Packet) (q i:ℕ) (t:Fin 13):
    b.dims q i t=if t=11 then q else if t=12 then i else b.dims 0 0 t:=by
  fin_cases t <;>rfl

theorem readdress {α:Type} {src:α→Files.Word} (b:α→Packet) (q i:α→ℕ)
    (raw:Prints src (fun a=>Fields.bits ((b a).raw 0 0)))
    (row:Prints src (fun a=>tally (q a))) (col:Prints src (fun a=>tally (i a))):
    Prints src (fun a=>Fields.bits ((b a).raw (q a) (i a))):=by
  let old:=fun a=>(b a).dims 0 0
  let next:=fun a=>(b a).dims (q a) (i a)
  have get (t:Fin 13):Prints src (fun a=>tally (old a t)):=
    raw.then_ (raw_field old (fun a=>(b a).payload) (by decide:13≤252) t)
  apply reheader (by decide:13≤252) old next (fun a=>(b a).payload) raw
  intro t
  change Prints src (fun a=>tally ((b a).dims (q a) (i a) t))
  by_cases first:t=11
  · exact row.congr (fun a=>congrArg tally (by rw [retarget_value,if_pos first]))
  · by_cases last:t=12
    · exact col.congr (fun a=>congrArg tally (by rw [retarget_value,if_neg first,if_pos last]))
    · apply (get t).congr
      intro a
      exact congrArg tally ((retarget_value (b a) (q a) (i a) t).trans (by simp only [if_neg first,if_neg last];rfl)).symm

theorem position_outer:Prints Position.file (fun v=>v.1.file):=
  fst_ (fun v:Position=>v.1.file) (fun v=>tally v.2.val)
theorem position_number:Prints Position.file (fun v=>tally v.2.val):=
  snd_ (fun v:Position=>v.1.file) (fun v=>tally v.2.val)
theorem position_base:Prints Position.file (fun v=>tally (v.1.b.n+1)):=by
  have B:Prints Request.file (fun a=>tally a.b.n):=initial_field 2
  exact (position_outer.then_ (B.reindex (fun v:Position=>v.1))).successor

theorem request_width:Prints Request.file (fun a=>tally a.w):=(copy Request.file).first

attribute [local irreducible] Packet.raw Packet.query Request.file Position.file Request.count

theorem position_row:Prints Position.file (fun v=>tally (v.1.row v.2)):=
  NativePublicNumbers.quotient_from Position.file (fun v=>v.2.val) (fun v=>v.1.b.n+1)
    (fun _=>Nat.zero_lt_succ _) position_number position_base

theorem position_col:Prints Position.file (fun v=>tally (v.1.col v.2)):=by
  let ns:=fun v:Position=>![v.2.val,v.1.b.n+1,v.1.row v.2]
  have vals (j:Fin 3):Prints Position.file (fun v=>tally (ns v j)):=by
    fin_cases j
    · exact position_number
    · exact position_base
    · exact position_row
  apply (term Position.file (by decide:3≤252) ns vals ((Term.var 0).minus ((Term.var 1).times (.var 2)))).congr
  intro v
  change tally (ns v 0-((Term.var 1).times (.var 2)).eval (ns v))=_
  rw [Term.times_value]
  change tally (v.2.val-(v.1.b.n+1)*v.1.row v.2)=tally (v.1.col v.2)
  exact congrArg tally Nat.mod_eq_sub_mul_div.symm

theorem pair_address:Prints Position.file (fun v=>Fields.bits (v.1.b.raw (v.1.row v.2) (v.1.col v.2))):=by
  have ctx:=position_outer.then_ (initial_raw.reindex (fun v:Position=>v.1))
  exact readdress (src:=Position.file) (fun v:Position=>v.1.b) (fun v=>v.1.row v.2) (fun v=>v.1.col v.2)
    ctx position_row position_col

theorem matrix_questions (C e:ℕ):
    Computes Request.file (fun a=>Scratch.Map.records (a.questions C e)):=by
  let part:=fun (a:Request) (j:ℕ)=>Scratch.Map.records (a.cards C e j)
  have outer:=position_outer
  have low:Prints Position.file (fun v=>tally v.1.b.p):=outer.then_ ((initial_field 0).reindex Sigma.fst)
  have high:Prints Position.file (fun v=>tally v.1.w):=outer.then_ (request_width.reindex (fun v:Position=>v.1))
  have q:=pair_address.then_ (count_compiled C e (fun v:Position=>v.1.b) (fun v=>v.1.row v.2) (fun v=>v.1.col v.2))
  have each:Computes Position.file (fun v=>part v.1 v.2.val):=
    menu q low high (fun v=>(Nat.zero_le _).trans_lt v.1.b.budget)
  have exact_each:Computes (fun v:Position=>pair v.1.file (tally v.2.val)) (fun v=>part v.1 v.2.val):=
    each.source_congr (fun x=>by unfold Position.file;rfl)
  apply (collected Request.file Request.count part count_field exact_each).congr
  intro a
  simp only [part,NativeDfsBatch.collected,Request.questions,Scratch.Map.records,List.flatMap_assoc]

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.matrix_questions
