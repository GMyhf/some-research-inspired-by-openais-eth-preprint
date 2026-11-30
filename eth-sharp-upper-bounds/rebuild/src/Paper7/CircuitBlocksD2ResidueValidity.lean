import Paper7.CircuitBlocksD2RootValidity
import Paper7.CircuitBlocksD2ResidueEntries
import Paper7.NativeBinaryIntegerCodec

/-! The residue alternative reads the prime as part of its actual input. Its
answer is the ordinary MSB numeral for the canonical field representative;
no height bound on the original signed tensor entries is required. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue
open NativeDfsActive NativeDfsLeaf.OwnerFile NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeIntegerMonomial

def digits (q:ℕ) (x:ℤ):=NativeJetBinaryPower.binary (residue q x)
theorem represents (q:ℕ) (prime:q.Prime) (x:ℤ):residue q (NativeJetInteger.integer false (digits q x))=residue q x:=by
  haveI:NeZero q:=⟨prime.ne_zero⟩
  simp only [digits,NativeJetInteger.integer,Bool.false_eq_true,if_false,NativeJetBinaryPower.binary_value]
  unfold residue;rw [Int.cast_natCast,ZMod.natCast_zmod_val]
theorem size (q:ℕ) (prime:q.Prime) (x:ℤ):(digits q x).length≤q:=by
  haveI:NeZero q:=⟨prime.ne_zero⟩
  have small:residue q x<q:=ZMod.val_lt _
  rw [digits,NativeJetBinaryPower.binary_length]
  exact Nat.size_le.mpr (small.trans Nat.lt_two_pow_self)

def canonicalJob (z:Task) (f:Entry z.g) (prime:z.q.Prime) (σ:Fin z.g.E→Bool) (i:Fin (z.g.V+z.g.H)):Job:=
  let spins:=(Query.mk (problem z f).geom σ i).ports
  let x:=f i spins
  ⟨⟨z,prime,i,spins,false,digits z.q x⟩,x,represents z.q prime x⟩
def RealEntries (z:Task) (f:Entry z.g) (prime:z.q.Prime) (D:Decider) (o:Fin D.k) (T W:ℕ):Prop:=
  ∀σ i,let j:=canonicalJob z f prime σ i
    ∃t≤T,FileCall.Returns D o (Fields.word (original j)) (Fields.word (answer j)) t W

theorem valid (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,
    ∀(z:Task) (f:Entry z.g) (prime:z.q.Prime) (T W:ℕ),
      RealEntries z f prime D o T W→let P:=A*((source z).length+1)^e
      (problem z f).valid Z out (P+T) (P+W):=by
  obtain ⟨Z,out,C,c,used⟩:=ordinary D o
  obtain ⟨B,d,sizes⟩:=SourceGraph.original.computes.size_bound
  have fee:PolyBound (fun n=>C*(81*(B*(n+1)^d+1)+n+1)^c):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨Z,out,A,e,?_⟩
  intro z f prime T W real_;dsimp only;intro σ i
  let j:=canonicalJob z f prime σ i;let n:=(source z).length;let P:=A*(n+1)^e
  let G:=C*((asked j).length+(answer j).length+1)^c
  obtain ⟨t,ht,run_⟩:=real_ σ i
  obtain ⟨u,hu,end_⟩:=used j t W run_
  have graphSize:(graph z).source.length≤B*(n+1)^d:=sizes z
  have req:(asked j).length≤81*((graph z).source.length+1):=
    request_length z (fun _ _=>false) (fun _ _=>[]) prime σ i
  have fmt:n=(z.g.E+z.g.V+z.g.H+z.q+(z.g.E+1)+(1+(z.g.V+z.g.H)*(z.q-2))+(content z).length+1)*8:=by
    dsimp only [n,source,Fields.bits];rw [List.length_ofFn,Batch.source_length]
  have small:(answer j).length≤z.q:=size z.q prime _
  have loc:((asked j).length+(answer j).length+1)≤81*(B*(n+1)^d+1)+n+1:=by omega
  have cap:G≤P:=(Nat.mul_le_mul_left C (Nat.pow_le_pow_left loc _)).trans (pay n)
  refine ⟨u,hu.trans (Nat.add_le_add cap ht),?_⟩
  have same:result j=PermissionCoordinateInput.words (p z) (ell z) (coefficient (p z) z.q (f i j.leaf.spins)):=tensor_words .. 
  rw [same] at end_;exact space_mono end_ (Nat.add_le_add_right cap W)

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue.valid
