import Paper7.WordMultiTapeRelativeSSA

/-! The relative predecessor table denotes an actual fan-in-two shared
Block. It has one binary gate per printed gate and a single zero gate
for unused initial wires. -/
namespace Paper7.WordSimulation.MultiTape.RelativeSSA
open Interpreter

def node (g : Gate) : Block ℕ ℕ:=((Block.binary (truth g.lut) g.x g.y).retain).project
  (fun i=>match i with | 0=>.inr () | n+1=>.inl n)
def chain : List Gate→Block ℕ ℕ
  | []=>.wire id | g::gs=>(node g).seq (chain gs)
def inputs (W : ℕ) : Block (Fin W) ℕ:=
  ((Block.constant false).retain).project (fun j=>if h:j<W then .inl ⟨W-1-j,by omega⟩ else .inr ())
def circuit (W : ℕ) (gs : List Gate) : Block (Fin W) (Fin W):=
  ((inputs W).seq (chain gs)).project (fun i=>W-1-i.val)

theorem node_value (g : Gate) (s : List Bool) : (node g).run (peek s)=peek (appendGate s g):=by
  funext j;cases j <;> rfl
theorem chain_value (gs : List Gate) (s : List Bool) : (chain gs).run (peek s)=peek (eval gs s):=by
  induction gs generalizing s with
  | nil=>rfl
  | cons g gs ih=>change (chain gs).run ((node g).run (peek s))=_;rw [node_value,ih];rfl

theorem inputs_value (W : ℕ) (m : ℤ→Bool) : (inputs W).run (fun i=>m i.val)=peek (segment W m):=by
  funext j
  by_cases h:j<W
  · let i:=W-1-j
    have hi : i<W:=by dsimp [i];omega
    have eq : W-1-i=j:=by dsimp [i];omega
    have b:=segment_at W i hi m []
    simp only [List.append_nil,eq] at b
    simpa only [inputs,Block.run_project,dif_pos h,Block.run_retain,Sum.elim_inl] using b.symm
  · have bound : (segment W m).length≤j:=by rw [segment_length];omega
    simp [inputs,h,peek,List.getElem?_eq_none bound,Block.run]

theorem complete (W : ℕ) (rs : List Row) (m : ℤ→Bool) (tail : List Bool)
    (within : Flat.Inside W rs) : ∃prev,eval (layers W rs) (segment W m++tail)=segment W (rows 0 m rs)++prev:=by
  induction rs generalizing m tail with
  | nil=>exact ⟨tail,rfl⟩
  | cons r rs ih=>
    have pos:=within r List.mem_cons_self
    have rest : Flat.Inside W rs:=fun t h=>within t (List.mem_cons_of_mem _ h)
    obtain ⟨past,eq⟩:=ih (writeRow 0 m r) (segment W m++tail) rest
    refine ⟨past,?_⟩
    change eval (batch W r++layers W rs) (segment W m++tail)=_
    change (batch W r++layers W rs).foldl appendGate _=_
    rw [List.foldl_append,show (batch W r).foldl appendGate (segment W m++tail)=_ from batch_eval W r m tail pos.1 pos.2.1]
    exact eq

theorem original (W : ℕ) (rs : List Row) (m : ℤ→Bool) (within : Flat.Inside W rs) :
    (circuit W (layers W rs)).run (fun i=>m i.val)=fun i=>rows 0 m rs i.val:=by
  obtain ⟨tail,run_⟩:=complete W rs m [] within
  simp only [List.append_nil] at run_
  funext i
  change (chain (layers W rs)).run ((inputs W).run (fun j=>m j.val)) (W-1-i.val)=_
  rw [inputs_value,chain_value,run_,segment_at W i.val i.isLt]

theorem chain_gates (gs : List Gate) : (chain gs).gates=gs.length:=by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>simp [chain,node,Block.gates,ih,Nat.add_comm]

theorem gate_count (W : ℕ) (rs : List Row) : (circuit W (layers W rs)).gates=1+W*rs.length:=by
  simp [circuit,inputs,Block.gates,chain_gates,size]

end Paper7.WordSimulation.MultiTape.RelativeSSA
#print axioms Paper7.WordSimulation.MultiTape.RelativeSSA.original
#print axioms Paper7.WordSimulation.MultiTape.RelativeSSA.gate_count
