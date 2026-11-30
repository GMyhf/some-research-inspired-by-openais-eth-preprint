import SharpFlowerShapeBounds
import SharpFlowerLocalPolynomial

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace NormInput

def bound (x : NormInput) : ℕ := 16*((records x.rows).length+1)
private theorem row_count (x : NormInput) : x.rows.length≤(records x.rows).length := by
  rw [records_len]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.rows.length (show 1≤2*x.n+1 by omega)
private theorem slots_fit (x : NormInput) : x.n≤(records x.rows).length := by
  rw [records_len]
  have q := Nat.mul_le_mul_right (2*x.n+1) x.positive
  rw [Nat.one_mul] at q
  omega

theorem live_bound (x : NormInput) (j : ℕ) (h : j≤x.rows.length) :
    (x.live j).length≤x.bound := by
  have t := x.acc_len_le j
  have a : (records (x.acc j)).length≤(records x.rows).length := by
    rw [records_len,records_len]
    exact Nat.mul_le_mul_right _ (t.trans h)
  have b : (records (x.rows.drop j)).length≤(records x.rows).length := by
    rw [records_len,records_len,List.length_drop]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have c := x.row_count
  simp only [live,normState,pair_length,tally,List.length_replicate,bound]
  omega

theorem inner_bound (x : NormInput) (j : ℕ) (hj:j<x.rows.length) (i : ℕ)
    (hi:i≤x.rows.length) : ((x.query j hj).live i).length≤x.bound := by
  have b : (records (x.rows.drop i)).length≤(records x.rows).length := by
    rw [records_len,records_len,List.length_drop]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have c := x.row_count
  have d := x.slots_fit
  simp only [query,AbsorbQuery.live,blockState,pair_length,bits,List.length_ofFn,
    tally,List.length_replicate,List.length_singleton,bound]
  omega

end NormInput

/-- Explicit same-run bounds for the full nested normalization loop.
No assumption is made about duplicate or subsumed rows in the source file. -/
theorem actual_normalize_poly :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c A a K e L l : ℕ, ∀ x : NormInput,
      let B:=x.bound
      let N:=x.rows.length
      let inner:=72*(B+1)+28*(A*(B+2)^a)+64
      let cost:=C*(2*B+2)^c+K*(2*B+1)^e+(N+1)*inner
      let price:=72*(B+1)+28*cost+64
      let fixed:=L*(2*B+1)^l
      ∃ t≤fixed+N*price, ∃ R≤fixed+price,
        FileCall.Returns Z o (Fields.word (x.live 0))
          (Fields.word (x.live x.rows.length)) t R := by
  classical
  obtain ⟨D,d,C,c,A,a,K,e,step⟩ := actual_norm_step
  obtain ⟨Z,o,L,l,work⟩ := original D d
  refine ⟨Z,o,C,c,A,a,K,e,L,l,?_⟩
  intro x
  let B:=x.bound
  let N:=x.rows.length
  let inner:=72*(B+1)+28*(A*(B+2)^a)+64
  let cost:=C*(2*B+2)^c+K*(2*B+1)^e+(N+1)*inner
  let price:=72*(B+1)+28*cost+64
  let fixed:=L*(2*B+1)^l
  let halt:=fun j=>decide (N≤j)
  have leaf (j : ℕ) (hj:j<N) : ∃ t≤cost, ∃ R≤cost,
      FileCall.Returns D d (Fields.word (false::x.live j))
        (Fields.word (halt (j+1)::x.live (j+1))) t R := by
    let z:=x.tick j hj
    let fee:=fun i=>A*((false::z.q.live i).length+1)^a
    let G := C*(z.input.length+(z.q.live N).length+1)^c
    let F := K*((z.q.live 0).length+(z.q.live N).length+1)^e
    have words (i : ℕ) (hi:i≤N) : (z.q.live i).length≤B := x.inner_bound j hj i hi
    have round (i : ℕ) (hi:i<N) : fee i≤ A*(B+2)^a := by
      have w := words i hi.le
      change A*((false::z.q.live i).length+1)^a≤_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [List.length_cons];omega) _)
    have both := controller_tariff z.q.live fee fee N B (A*(B+2)^a) words round round
    have GF : G≤C*(2*B+2)^c := by
      have p : z.input.length≤B+1 := by
        change (x.tick j hj).input.length≤B+1
        rw [(x.tick_eq j hj).1,List.length_cons]
        exact Nat.add_le_add_right (x.live_bound j hj.le) _
      have q := words N le_rfl
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have FF : F≤K*(2*B+1)^e := by
      have u := words 0 (Nat.zero_le _)
      have v := words N le_rfl
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨t,ht,ret⟩ := step z
    change t≤G+F+spent z.q.live fee N at ht
    have T0 : spent z.q.live fee N≤N*inner := both.1
    have R0 : spaceAt z.q.live fee N≤ inner := both.2
    have paid : inner≤(N+1)*inner := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have cap : max F (spaceAt z.q.live fee N) ≤ K*(2*B+1)^e+(N+1)*inner :=
      max_le (by omega) (by omega)
    have z0 : z.input=false::x.live j := (x.tick_eq j hj).1
    have z1 : z.output=halt (j+1)::x.live (j+1) := (x.tick_eq j hj).2
    change FileCall.Returns D d (Fields.word z.input) (Fields.word z.output) t
      (G+max F (spaceAt z.q.live fee N)) at ret
    rw [z0,z1] at ret
    refine ⟨t,?_,G+max F (spaceAt z.q.live fee N),?_,ret⟩
    · unfold cost
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · unfold cost
      omega
  let T j := if h:j<N then (leaf j h).choose else 0
  let W j := if h:j<N then (leaf j h).choose_spec.2.choose else 0
  have cert : Runs D d N x.live T W halt := by
    refine ⟨by simp [halt,N,x.positive.ne'],by simp [halt],?_⟩
    intro j hj
    exact ⟨by simp [halt,not_le.mpr hj],
      by simpa only [T,W,dif_pos hj] using (leaf j hj).choose_spec.2.choose_spec.2⟩
  have major := controller_tariff x.live T W N B cost (x.live_bound)
    (fun j hj=>by simpa only [T,dif_pos hj] using (leaf j hj).choose_spec.1)
    (fun j hj=>by simpa only [W,dif_pos hj] using (leaf j hj).choose_spec.2.choose_spec.1)
  obtain ⟨t,ht,ret⟩ := work N x.live T W halt cert
  let p:=L*((x.live 0).length+(x.live N).length+1)^l
  have small : p≤fixed := by
    have u := x.live_bound 0 (Nat.zero_le _)
    have v := x.live_bound N (show N≤x.rows.length from le_rfl)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have A1 : spent x.live T N≤N*price := major.1
  have A2 : spaceAt x.live W N≤price := major.2
  refine ⟨t,?_,max p (spaceAt x.live W N),?_,ret⟩
  · change t≤p+spent x.live T N at ht
    change t≤fixed+N*price
    exact ht.trans (Nat.add_le_add small A1)
  · change max p (spaceAt x.live W N)≤fixed+price
    exact max_le (small.trans (Nat.le_add_right _ _)) (A2.trans (Nat.le_add_left _ _))

#print axioms actual_normalize_poly
end ETHSharpOuter.SparseDfs.Flower
