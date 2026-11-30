import Paper7.CircuitBlocksLocalGraphRoot
import Paper7.CircuitBlocksD2OriginalAlgorithms
import Paper7.NativeBinaryPaddedCodec
/-! Original D3 vertex callback at the exact combined vertex numbers
and increasing physical edge order consumed by the D2 algorithm. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source SharedCircuit TruthCNF BlockEntry NativeDfsNetwork.BareGraph NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Monomial.SourceGraph
structure Partition where
  w:ℕ
  g:ℕ
  b:ℕ
  owners:Owners w g b
  program:Program (Gate (Fin w)) g
  output:Fin g
  labels:b≤w+g

theorem occupied {w g b} (O:Owners w g b) (assign:Function.Surjective (producer O)):b≤w+g:=by
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_le_of_surjective (producer O) assign

abbrev Partition.O (x:Partition):=x.owners
abbrev Partition.P (x:Partition):=x.program
abbrev Partition.L (x:Partition):=vertices x.O x.P
abbrev Partition.R (x:Partition):=wires x.O x.P
abbrev Partition.M (x:Partition):=x.R*2
def Partition.data (x:Partition):Data:=⟨x.M,x.L,x.R,0,leftId x.O x.P,rightId x.O x.P,Emit.dark,Emit.dark⟩
def Partition.original (x:Partition):=Emit.bare x.O x.P x.output
def Partition.S (x:Partition):=(CircuitEncoding.Code.write (QuadraticVerifier.RankReduction.Physical.GateQueries.circuit x.P x.output)).length
def Partition.I (x:Partition):=interfaces x.O x.P
def Partition.main (x:Partition):=x.S+x.w+x.I
noncomputable def Partition.height (x:Partition):=Finset.univ.sup (hidden x.O x.P)

def bits (bs:List Bool) (i:Fin n):Bool:=bs[i.val]?.getD false
theorem bits_ofFn (X:Fin n→Bool):bits (List.ofFn X)=X:=by funext i;simp [bits,i.isLt]

def Partition.amount_ (x:Partition) (i:Fin (x.L+x.R)) (bs:List Bool):ℕ:=
  if h:i.val<x.b then amount x.O x.P ⟨i.val,h⟩ x.output (bits bs) else (equality bs).toNat

def Partition.mag (x:Partition):Magnitude x.data:=fun i bs=>(BitStream.low (x.w+1) (x.amount_ i bs) []).reverse
def Partition.sign (x:Partition):Sign x.data:=fun _ _=>false
theorem amount_limit (x:Partition) (j:Fin x.b) (Y:Fin (arity x.O x.P j)→Bool):
    amount x.O x.P j x.output Y≤2^x.w:=by
  have same:=congrArg Int.toNat (entry_count x.O x.P j x.output Y)
  change ((_ :ℕ):ℤ).toNat=amount x.O x.P j x.output Y at same
  rw [Int.toNat_natCast] at same;rw [←same]
  exact (tally_le ..).trans (Nat.pow_le_pow_right (by decide) (Ordinal.bound _ _))

theorem amount_fits (x:Partition) (i:Fin (x.L+x.R)) (bs:List Bool):x.amount_ i bs<2^(x.w+1):=by
  rw [pow_succ];have pos:=Nat.two_pow_pos x.w
  unfold Partition.amount_;split
  next h=>have z:=amount_limit x ⟨i.val,h⟩ (bits bs);omega
  next _=>cases equality bs <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem decoded (x:Partition) (i:Fin (x.L+x.R)) (bs:List Bool):
    entries x.sign x.mag i bs=(x.amount_ i bs:ℤ):=by
  change (NativeJetBinaryPower.exponent ((BitStream.low (x.w+1) (x.amount_ i bs) []).reverse):ℤ)=_
  rw [NativeJetBinaryPower.padded_value,Nat.mod_eq_of_lt (amount_fits ..)]

theorem id_block (x:Partition) (j:Fin x.b):(vertexId x.O x.P (.inl j)).val=j.val:=rfl

theorem id_copy (x:Partition) (j:(chain x.O x.P).Pin):x.b≤(vertexId x.O x.P (.inr j)).val:=by
  change x.b≤x.b+(pinOrder x.O x.P j).val;omega

theorem read_block (x:Partition) (j:Fin x.b) (X:Fin x.M→Bool):
    (x.amount_ (Fin.castAdd x.R (vertexId x.O x.P (.inl j))) (packet (lhsMask x.O x.P (.inl j)) X):ℤ)=
      (graph x.O x.P x.output).lval (.inl j) (X∘edgeId x.O x.P):=by
  rw [Partition.amount_,dif_pos (show (Fin.castAdd x.R (vertexId x.O x.P (.inl j))).val<x.b from j.isLt),block_packet,bits_ofFn]
  exact at_graph .. 

theorem read_copy (x:Partition) (j:(chain x.O x.P).Pin) (X:Fin x.M→Bool):
    (x.amount_ (Fin.castAdd x.R (vertexId x.O x.P (.inr j))) (packet (lhsMask x.O x.P (.inr j)) X):ℤ)=
      (graph x.O x.P x.output).lval (.inr j) (X∘edgeId x.O x.P):=by
  have h:x.b≤(Fin.castAdd x.R (vertexId x.O x.P (.inr j))).val:=id_copy x j
  rw [Partition.amount_,dif_neg (Nat.not_lt.mpr h)]
  exact (copy_value ..).symm

theorem read_wire (x:Partition) (j:(chain x.O x.P).Wire) (X:Fin x.M→Bool):
    (x.amount_ (Fin.natAdd x.L (wireId x.O x.P j)) (packet (rhsMask x.O x.P j) X):ℤ)=
      (graph x.O x.P x.output).rval j (X∘edgeId x.O x.P):=by
  have h:x.b≤(Fin.natAdd x.L (wireId x.O x.P j)).val:=by
    change x.b≤(x.b+total x.O x.P)+(wireId x.O x.P j).val;omega
  rw [Partition.amount_,dif_neg (Nat.not_lt.mpr h)]
  exact (subdivision_value ..).symm

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.read_block
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.decoded
