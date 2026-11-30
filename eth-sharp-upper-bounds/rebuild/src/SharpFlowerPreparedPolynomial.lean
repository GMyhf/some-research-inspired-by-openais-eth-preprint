import SharpFlowerPreparedRank
import SharpFlowerReportPolynomial

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace PreparedRank
variable {k : ℕ}

/-- Length of the actual new report request, measured against the
materialized positive compact input. Physical powers do not occur for free. -/
theorem request_len (x : PreparedRank k) :
    x.winner.source.length+1≤24*(x.current.prepared.length+1)+2*(x.current.prepared.length+1)^k := by
  let L:=x.current.prepared.length+1
  have dims : x.current.fuel≤L ∧ x.current.vars≤L ∧ x.current.M≤L ∧ (records x.rows).length≤L := by
    unfold L
    simp only [CurrentCodec.prepared,if_neg x.fuel_pos.ne',CurrentCodec.header,CurrentCodec.compactFrame,
      pair_length,tally,List.length_replicate,rows,ReverseBitmap.output,AnyCompact.out]
    omega
  obtain ⟨f,n,m,r⟩ := dims
  have z : 1≤L := by unfold L;omega
  have p := Nat.pow_le_pow_left m k
  change (pair (tally x.current.fuel) (pair (tally (2*x.current.vars))
    (pair (tally x.current.M) (pair (mask x.w 0) (records x.rows))))).length+1≤24*L+2*L^k
  simp only [pair_length,tally,List.length_replicate,size,w]
  omega

theorem actual_classify_poly (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e B b C c P p : ℕ, ∀ x : PreparedRank k,
      let L:=x.current.prepared.length+1
      let U:=24*L+2*L^k
      let N:=(k+1)*U^k
      let D:=64*(U+N+k+(k+1)*(k+1)+10)
      let fixed:=K*(2*D+1)^e
      let price:=72*(D+1)+28*(A*(8*D)^a)+64
      let boot:=B*U^b
      let report:=C*(U+D)^c
      let send:=P*L^p
      ∃ t≤send+report+boot+fixed+N*price+2, ∃ W≤send+report+boot+fixed+price,
        FileCall.Returns Z o (Fields.word x.current.prepared) (Fields.word x.winner.report) t W := by
  obtain ⟨D,d,A,a,K,e,B,b,C,c,go⟩ := actual_ranked_report_poly k
  obtain ⟨Z,o,P,p,send⟩ := forward (request k) D d
  refine ⟨Z,o,A,a,K,e,B,b,C,c,P,p,?_⟩
  intro x
  let V:=x.winner.source.length+1
  let U:=24*(x.current.prepared.length+1)+2*(x.current.prepared.length+1)^k
  let nv:=(k+1)*V^k
  let nu:=(k+1)*U^k
  let dv:=64*(V+nv+k+(k+1)*(k+1)+10)
  let du:=64*(U+nu+k+(k+1)*(k+1)+10)
  let pv:=72*(dv+1)+28*(A*(8*dv)^a)+64
  let pu:=72*(du+1)+28*(A*(8*du)^a)+64
  have v : V≤U := x.request_len
  have n : nv≤nu := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)
  have d : dv≤du := by unfold dv du;omega
  have q : pv≤pu := by
    have h := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 d) a)
    unfold pv pu
    omega
  have fixed : K*(2*dv+1)^e≤K*(2*du+1)^e :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have boot : B*V^b≤B*U^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)
  have report : C*(V+dv)^c≤C*(U+du)^c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have cost : nv*pv≤nu*pu := Nat.mul_le_mul n q
  obtain ⟨t,ht,W,hW,ret⟩ := go x.winner
  obtain ⟨s,hs,out⟩ := send x (Fields.word x.winner.report) t W ret
  let front:=P*(x.current.prepared.length+1)^p
  change t≤C*(V+dv)^c+B*V^b+1+K*(2*dv+1)^e+nv*pv at ht
  change W≤C*(V+dv)^c+B*V^b+K*(2*dv+1)^e+pv at hW
  change s≤front+1+t at hs
  refine ⟨s,?_,max front W,?_,out⟩
  · change s≤front+C*(U+du)^c+B*U^b+K*(2*du+1)^e+nu*pu+2
    omega
  · change max front W≤front+C*(U+du)^c+B*U^b+K*(2*du+1)^e+pu
    exact max_le (by omega) (by omega)

/- All exponents may depend on width k only; no input-dependent exponent. -/
#print axioms actual_classify_poly
end PreparedRank
end ETHSharpOuter.SparseDfs.Flower
