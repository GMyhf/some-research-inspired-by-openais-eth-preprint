import Paper7.NativeValueSpaceConfigurations
import Paper7.NativeValueAddressList

/-! A single language on binary strings parses an arbitrary ordinary
machine's complete finite table, its bit input, and the actual unary
work-space allowance. Its membership algorithm exhausts the proven
finite configuration bound. -/
namespace Paper7.NativeValueOracle.BoundedSpace
open NativeDfsControl NativeDfsControl.Files WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages
set_option maxHeartbeats 650000

abbrev TableCode:= (q:ℕ)×(k:ℕ)×((Fin (2^(q+k*2))→Option (Action q k 2))×(Fin q→Bool)×Fin q)
def packed (D:Decider):TableCode:=⟨D.q,D.k,(fun i=>D.machine.table[i]),D.control,D.accept⟩
def unpack:TableCode→Decider
  | ⟨q,k,table,control,accept⟩=>⟨q,k,⟨Vector.ofFn table⟩,control,accept⟩
theorem unpacked (D:Decider):unpack (packed D)=D:=by
  obtain ⟨q,k,⟨table⟩,control,accept⟩:=D
  change Decider.mk q k ⟨Vector.ofFn (fun i=>table[i])⟩ control accept=_
  rw [show Vector.ofFn (fun i:Fin (2^(q+k*2))=>table[i])=table from Vector.ext (fun _ _=>by simp)]
def identifier (D:Decider):ℕ:=Encodable.encode (packed D)
def raw (D:Decider) (x:Input) (s:ℕ):Files.Word:=Fields.natField (identifier D)++pair (Fields.bits x) (tally s)
def parse (w:Files.Word):Option (Decider×Input×ℕ):=do
  let (id_,body)←Fields.readNat w
  let bytes←Encodable.decode (α:=TableCode) id_
  let (bits,space)←splitHeader body
  if space.all id then pure (unpack bytes,Fields.word bits,space.length) else none

theorem parsed (D:Decider) (x:Input) (s:ℕ):parse (raw D x s)=some (D,x,s):=by
  have body:splitHeader (Files.pair (Fields.bits x) (tally s))=some (Fields.bits x,tally s):=by
    convert split_header (Fields.bits x) (tally s) using 1
    simp [Files.pair,Counter.Tagged.pairWord,header]
  unfold parse raw
  rw [Fields.read_field]
  simp only [identifier,Encodable.encodek,bind,Option.bind_some,body,unpacked,Fields.word_bits]
  simp [tally]
def language (w:Files.Word):Bool:=(parse w).elim false (fun p=>decideTriple p.1 p.2.1 p.2.2)
theorem answered (D:Decider) (x:Input) (s:ℕ):language (raw D x s)=true ↔ Accepts D x s:=by
  rw [language,parsed,Option.elim_some];exact decided D x s
theorem written {α:Type} (D:Decider) (w:α→Files.Word) (x:α→Input) (s:α→ℕ)
    (input:Prints w (Fields.bits∘x)) (room:Prints w (fun a=>tally (s a))):
    Prints w (fun a=>raw D (x a) (s a)):=(constant w (Fields.natField (identifier D))).append (input.both room)

theorem scanned_cells (D:Decider) (x:Input) (t r:ℕ)
    (space:QuadraticVerifier.RankReduction.Physical.Walsh.Replay.Contained D.machine (D.initial x) t r):
    Within D x (D.k*(2*r+1)) t:=by
  by_cases zero:D.k=0
  · let W:Windows D.k (D.k*(2*r+1)):=⟨fun i=>Fin.elim0 (Fin.cast zero i),fun i=>Fin.elim0 (Fin.cast zero i)⟩
    refine ⟨W,?_,fun _ i=>Fin.elim0 (Fin.cast zero i)⟩
    unfold Windows.size;haveI:IsEmpty (Fin D.k):=⟨fun i=>Fin.elim0 (Fin.cast zero i)⟩
    simp
  have one:1≤D.k:=by omega
  have cost:2*r+1≤D.k*(2*r+1):=Nat.le_mul_of_pos_left _ one
  let pos:Fin (D.k*(2*r+1)+1):=⟨r,by omega⟩
  let W:Windows D.k (D.k*(2*r+1)):=⟨fun _=>pos,fun _=>pos⟩
  refine ⟨W,?_,fun j i=>space j.val (by have:=j.isLt;omega) i⟩
  simp only [W,Windows.size,pos,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [show r+1+r=2*r+1 by omega]
end Paper7.NativeValueOracle.BoundedSpace
#print axioms Paper7.NativeValueOracle.BoundedSpace.answered
#print axioms Paper7.NativeValueOracle.BoundedSpace.scanned_cells
