import Paper7.WordMultiTapeRelativePrinter
import Paper7.WordMultiTapeFlatExecution

/-! The raw wire interface has only the original input variables and
one fixed zero anchor. The gate file physically generates every
additional zero memory slot before the usual immutable layers. -/
namespace Paper7.WordSimulation.MultiTape.RelativeSSA
open CounterCode.Stmt.Emitter

def zeroGate : Gate:=⟨0,0,Flat.mask (fun _ _=>false)⟩
def padding (n W : ℕ):=List.replicate (W-n) zeroGate
def rawGates (n W : ℕ) (rs : List Interpreter.Row):=padding n W++layers W rs
def rawCircuit (n W : ℕ) (gs : List Gate) : Block (Fin n) (Fin W):=
  ((inputs n).seq (chain gs)).project (fun i=>W-1-i.val)

theorem zeros (h : ℕ) (s : List Bool) : eval (List.replicate h zeroGate) s=List.replicate h false++s:=by
  induction h with
  | zero=>rfl
  | succ h ih=>
    rw [List.replicate_succ' (a:=zeroGate)]
    change (List.replicate h zeroGate++[zeroGate]).foldl appendGate s=_
    rw [List.foldl_append,show (List.replicate h zeroGate).foldl appendGate s=_ from ih]
    simp [appendGate,zeroGate,Flat.mask_value,List.replicate_succ]

theorem raised (bits : Fin n→Bool) (r : ℕ) : segment (n+r) (Flat.external bits)=List.replicate r false++segment n (Flat.external bits):=by
  induction r with
  | zero=>simp
  | succ r ih=>
    have none_ : Flat.external bits ((n+r:ℕ):ℤ)=false:=by unfold Flat.external;rw [dif_neg (by simp only [Int.toNat_natCast];omega)]
    rw [Nat.add_succ,show segment ((n+r)+1) (Flat.external bits)=Flat.external bits ((n+r:ℕ):ℤ)::segment (n+r) (Flat.external bits)
      from by simp [segment,List.range_succ]]
    rw [none_,ih];rfl

theorem raw_value (bits : Fin n→Bool) (W : ℕ) (space : n≤W) (rs : List Interpreter.Row) :
    (rawCircuit n W (rawGates n W rs)).run bits=
      (circuit W (layers W rs)).run (fun j=>Flat.external bits j.val):=by
  have input_ : (inputs n).run bits=peek (segment n (Flat.external bits)):=by
    simpa only [Flat.external_at] using inputs_value n (Flat.external bits)
  have grown:=raised bits (W-n);rw [Nat.add_sub_of_le space] at grown
  funext i
  change (chain (padding n W++layers W rs)).run ((inputs n).run bits) _=(chain (layers W rs)).run ((inputs W).run _) _
  rw [input_,inputs_value,chain_value,chain_value]
  change peek ((padding n W++layers W rs).foldl appendGate _) _=_
  rw [List.foldl_append]
  have init_ : (padding n W).foldl appendGate (segment n (Flat.external bits))=segment W (Flat.external bits):=(zeros ..).trans grown.symm
  rw [init_];rfl

theorem raw_count (n W : ℕ) (rs : List Interpreter.Row) :
    (rawCircuit n W (rawGates n W rs)).gates=1+(W-n)+W*rs.length:=by
  simp [rawCircuit,rawGates,padding,inputs,Block.gates,chain_gates,size,Nat.add_assoc]

def rawPrinter (n W : Term k) (F : Family k):=
  append (forBound (W.minus n) (text (record zeroGate))) (printer F W)
theorem const_records (h : ℕ) : (List.range h).flatMap (fun _=>record zeroGate)=file (List.replicate h zeroGate):=by
  induction h with
  | zero=>rfl
  | succ h ih=>rw [List.range_succ,List.flatMap_append,ih,List.replicate_succ' (a:=zeroGate)];simp [file]

theorem printed_raw (n W : Term k) (F : Family k) (v : Fin k→ℕ) :
    (rawPrinter n W F).text v=file (rawGates (n.eval v) (W.eval v) (F.rows v)):=by
  simp only [rawPrinter,append,repeated,text_value,Term.minus,Term.eval,Bin.eval,const_records,prints,rawGates,padding,file,List.flatMap_append]

end Paper7.WordSimulation.MultiTape.RelativeSSA
#print axioms Paper7.WordSimulation.MultiTape.RelativeSSA.raw_value
#print axioms Paper7.WordSimulation.MultiTape.RelativeSSA.printed_raw
