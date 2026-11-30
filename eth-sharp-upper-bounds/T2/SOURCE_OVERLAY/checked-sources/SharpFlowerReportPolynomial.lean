import SharpFlowerFullPolynomial
import SharpFlowerWinnerBranch

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

/-- Explicit polynomial clock and radius for the complete *positive
numerical classifier*, from its actual serialized normalized-row input
through bootstrap, all candidate visits, and the source branch report. -/
theorem actual_ranked_report_poly (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e B b C c : ℕ, ∀ x : WinnerBranch k,
      let L := x.source.length+1
      let N := (k+1)*L^k
      let D := 64*(L+N+k+(k+1)*(k+1)+10)
      let fixed := K*(2*D+1)^e
      let price := 72*(D+1)+28*(A*(8*D)^a)+64
      let pre := B*L^b
      let report := C*(L+D)^c
      ∃ t≤report+pre+1+fixed+N*price, ∃ W≤report+pre+fixed+price,
        FileCall.Returns Z o (Fields.word x.source) (Fields.word x.report) t W := by
  obtain ⟨F,f,K,e,A,a,loop_⟩ := actual_full_scan_poly k
  obtain ⟨P,p,B,b,boot⟩ := forward (scan_bootstrap k) F f
  let mid := fun x : WinnerBranch k=>pair (x.x.state x.x.limit) x.source
  have post : Prints mid (fun x=>x.input) := by
    have left : Prints mid (fun x=>x.x.state x.x.limit) := fst_ _ _
    have right : Prints mid (fun x=>x.source) := snd_ _ _
    exact right.first.both left
  have pre' : Prints (WinnerBranch.source (k:=k)) (fun x=>x.x.body) :=
    snd_ (fun x : WinnerBranch k=>tally x.fuel) (fun x=>x.x.body)
  obtain ⟨Z,o,C,c,finish⟩ := callback pre' (post.then_ (WinnerBranch.actual_branch_request k)) P p
  refine ⟨Z,o,A,a,K,e,B,b,C,c,?_⟩
  intro x
  let L:=x.source.length+1
  let N:=(k+1)*L^k
  let D:=64*(L+N+k+(k+1)*(k+1)+10)
  let fixed:=K*(2*D+1)^e
  let price:=72*(D+1)+28*(A*(8*D)^a)+64
  let pre:=B*L^b
  let report:=C*(L+D)^c
  have body : x.x.body.length+1≤L := by
    change x.x.body.length+1≤(pair (tally x.fuel) x.x.body).length+1
    rw [pair_length]
    omega
  have vn : x.x.n+1≤L := by
    have old : x.x.n+1≤x.x.body.length+1 := by
      unfold ScanInput.body
      simp only [pair_length,tally,List.length_replicate]
      omega
    exact old.trans body
  have visits : x.x.limit≤N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vn k)
  have bnd : x.x.bound≤D := by unfold ScanInput.bound D;omega
  have st : (x.x.state x.x.limit).length≤D := (x.x.state_bound le_rfl).trans bnd
  have endP : C*(x.source.length+(x.x.state x.x.limit).length+1)^c≤report :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have startP : B*(x.x.body.length+1)^b≤pre :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left body _)
  have fixedP : K*(2*x.x.bound+1)^e≤fixed := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have pay : A*(8*x.x.bound)^a≤A*(8*D)^a :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ bnd) _)
  have tickP : 72*(x.x.bound+1)+28*(A*(8*x.x.bound)^a)+64≤price := by unfold price;omega
  have allP : x.x.limit*(72*(x.x.bound+1)+28*(A*(8*x.x.bound)^a)+64)≤N*price :=
    Nat.mul_le_mul visits tickP
  obtain ⟨t,ht,W,hW,ret⟩ := loop_ x.x
  obtain ⟨v,hv,after⟩ := boot x.x (Fields.word (x.x.state x.x.limit)) t _ ret
  obtain ⟨m,hm,out⟩ := finish x v _ after
  let extra := C*(x.source.length+(x.x.state x.x.limit).length+1)^c
  let startCost := B*(x.x.body.length+1)^b
  change v≤startCost+1+t at hv
  change m≤extra+v at hm
  refine ⟨m,?_,extra+max startCost W,?_,out⟩
  · change t≤K*(2*x.x.bound+1)^e+
      x.x.limit*(72*(x.x.bound+1)+28*(A*(8*x.x.bound)^a)+64) at ht
    change m≤report+pre+1+fixed+N*price
    omega
  · change W≤K*(2*x.x.bound+1)^e+(72*(x.x.bound+1)+28*(A*(8*x.x.bound)^a)+64) at hW
    have h : max startCost W≤pre+fixed+price := max_le (by omega) (by omega)
    change extra+max startCost W≤report+pre+fixed+price
    omega

#print axioms actual_ranked_report_poly
end ETHSharpOuter.SparseDfs.Flower
