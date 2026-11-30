import Paper7.CircuitLanguageExactWidthTagSelect
import Paper7.CircuitLanguagePhysicalOutputs

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Relativized WitnessRows QuerySegments CircuitEncoding.Code

def expected (tag : Bool) (c : CircuitEncoding.Circuit (Fin w)):List Word:=
  let B:=CircuitEncoding.Code.width w c.gates
  pieces tag (header_ B w c.gates) (rowList B c.table) (field B (address c.output))
theorem input_shape (tag : Bool) (c : CircuitEncoding.Circuit (Fin w)):(expected tag c).flatten=packet (!tag) c:=pieces_flat ..
theorem seen (tag : Bool) (c : CircuitEncoding.Circuit (Fin w)) (N i j : Term k) (v : Fin k→ℕ)
    (sz:N.eval v=(packet tag c).length):
    (slot tag N i j).see v (Streaming.sym false (packet tag c))=((expected tag c)[i.eval v]?).bind (fun row=>row[j.eval v]?):=by
  let B:=CircuitEncoding.Code.width w c.gates
  let V:=extend (extend v B) c.gates
  let p:=plan tag N.up.up (last k).up (last (k+1))
  let raw:=Streaming.sym false (packet tag c)
  let pre:=header_ B w c.gates
  let rs:=rowList B c.table
  let tail:=field B (address c.output)
  have t:tail.length=B:=field_length ..
  have same:WitnessRows.Fits p V raw (expected tag c):=by
    apply layout_fit tag N.up.up (last k).up (last (k+1)) V pre tail rs
    · simpa only [V,Term.lifted] using sz
    · simp only [V,Term.lifted,last_at,t]
    · simp only [V,last_at,rs,rows_length]
    · rw [t];exact header_length ..
    · intro r h;rw [t];exact bytes_length _ _ r h
  have actual:=closed_value p (expected tag c) V raw same i.up.up j.up.up
  rw [slot,CompactOutput.Slot.see,found tag N _ c v sz,found tag N _ c v sz]
  change (localSlot tag N i j).see V raw=_
  simpa only [localSlot,p,V,Term.lifted] using actual

def height (N : Term k):=N.plus (.constant 2)
def columns (N : Term k):=(N.times (.constant 4)).plus (.constant 10)
def cell (tag : Bool) (N : Term k):=slot tag N.up.up (last k).up (last (k+1))
def stencil_ (tag : Bool) (N : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (cell tag N).mask) (FormulaFootprint.lifted (cell tag N).data)
def program (tag : Bool) (N : Term k):Family k:=.seq .empty (PairGrid.paint (height N) (columns N) (stencil_ tag N))
def output (tag : Bool) (N : Term k):=PairGrid.selection (height N) (columns N) (stencil_ tag N)
theorem file (tag : Bool) (c : CircuitEncoding.Circuit (Fin w)) (N : Term k) (v : Fin k→ℕ)
    (sz:N.eval v=(packet tag c).length):
    FamilyFile.result (program tag N) (output tag N) v (Streaming.sym false (packet tag c))=packet (!tag) c:=by
  let raw:=Streaming.sym false (packet tag c)
  let xs:=expected tag c
  let R:=(height N).eval v
  let H:=(columns N).eval v
  let f:=stencil_ tag N
  have row (r j : ℕ):(if f.value (env v r j 0) raw then some (f.value (env v r j 1) raw) else none)=
      (xs[r]?).bind (fun a=>a[j]?):=by
    let V:=extend (extend v r) j
    have col (h : ℕ):(column k).eval (env v r j h)=h:=(selections v r j h).2.2
    dsimp only [f];rw [stencil_,UniformTableau.branch_value,UniformTableau.branch_value,col,col]
    simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
    change (if (FormulaFootprint.lifted (cell tag N).mask).value (extend V 0) raw then some ((FormulaFootprint.lifted (cell tag N).data).value (extend V 1) raw) else none)=_
    rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
    simpa only [cell,V,Term.lifted,last_at] using seen tag c N.up.up (last k).up (last (k+1)) V (by simpa only [V,Term.lifted] using sz)
  rw [program,output,PairGrid.file,←input_shape]
  change (List.range R).flatMap (fun r=>(List.range H).filterMap (fun j=>if f.value (env v r j 0) raw then some (f.value (env v r j 1) raw) else none))=xs.flatten
  simp only [row]
  apply WitnessRows.collect
  · let B:=CircuitEncoding.Code.width w c.gates
    have n:N.eval v=4*B+1+c.gates*(tag.toNat+(6+2*B)):=sz.trans (size_packet tag c)
    have lower:=Nat.le_mul_of_pos_right c.gates (show 0<tag.toNat+(6+2*B) by omega)
    change (expected tag c).length≤N.eval v+2
    simp only [expected,pieces,List.length_append,List.length_singleton,List.length_map,rows_length];omega
  · intro s h
    let B:=CircuitEncoding.Code.width w c.gates
    have n:N.eval v=4*B+1+c.gates*(tag.toNat+(6+2*B)):=sz.trans (size_packet tag c)
    simp only [H,columns,Term.plus,Term.eval,Bin.eval,Term.times_value]
    change s∈expected tag c at h
    simp only [expected,pieces,List.mem_append,List.mem_singleton,List.mem_map] at h
    rcases h with rfl|⟨r,mem,rfl⟩|rfl
    · rw [header_length];change 3*B+1≤_;omega
    · rw [decorate_length,bytes_length _ _ r mem];change _+(6+2*B)≤_
      cases tag <;>simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] <;>omega
    · rw [field_length];change B≤_;omega

def N:Term 1:=.var 0
def printer (tag : Bool):=FamilyFile.transducer (program tag N) (output tag N)
def port (tag : Bool):Fin (printer tag).k:=FamilyFile.output (program tag N) (output tag N)
theorem translated (tag : Bool):∃K d : ℕ,∀{w : ℕ} (c : CircuitEncoding.Circuit (Fin w)),
    let x:=Fields.word (packet tag c);Decoder.At (printer tag) (port tag) x (Fields.word (packet (!tag) c)) (K*(x.1+1)^d):=by
  obtain ⟨K,d,run_⟩:=FamilyFile.files (program tag N) (output tag N)
  refine ⟨K,d,?_⟩;intro w c
  have run:=run_ (Fields.word (packet tag c))
  have right:FamilyFile.original (program tag N) (output tag N) (Fields.word (packet tag c))=packet (!tag) c:=by
    change FamilyFile.result _ _ (fun _=>(packet tag c).length) (Streaming.sym false (Fields.bits (Fields.word (packet tag c))))=_
    rw [Fields.bits_word];exact file tag c N _ rfl
  dsimp only at run
  rw [right] at run;exact run

end Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.translated
