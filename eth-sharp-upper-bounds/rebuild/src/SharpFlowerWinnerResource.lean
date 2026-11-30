import SharpFlowerRawCollectorPolynomial
import SharpFlowerRawNonempty

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace WinnerRaw
variable {k : ℕ}

theorem source_fields (x : WinnerRaw k) :
    let L:=x.input.length+1
    x.data.scan.n≤L ∧ x.data.scan.target≤L ∧ (records x.data.scan.rows).length≤L := by
  intro L
  change 2*x.data.request.vars≤L ∧ x.data.target≤L ∧ (records x.data.rows).length≤L
  have shape : x.input=pair [true] (pair (tally (x.w.fuel-1))
      (pair (bits (heart k x.w.hearth)) (pair (tally x.w.digits.target) x.w.x.body))) := by
    unfold input WinnerBranch.report
    rw [if_pos x.yes]
  change _≤x.input.length+1 ∧ _≤x.input.length+1 ∧ _≤x.input.length+1
  rw [shape,x.targetEq,x.rowEq,←x.nEq]
  simp only [ScanInput.body,pair_length,bits,List.length_ofFn,tally,List.length_replicate,List.length_singleton]
  omega

theorem request_len (x : WinnerRaw k) :
    x.data.input.length+1≤12*(x.input.length+1) := by
  obtain ⟨n,t,r⟩ := x.source_fields
  change 2*x.data.request.vars≤x.input.length+1 at n
  change x.data.target≤x.input.length+1 at t
  change (records x.data.rows).length≤x.input.length+1 at r
  simp only [SeededRaw.input,UnitsRequest.input,pair_length,bits,List.length_ofFn,tally,List.length_replicate]
  omega

theorem collector_bound (x : WinnerRaw k) :
    x.data.scan.bound≤16*(4*(x.input.length+1)+(x.input.length+1)*(2*(x.input.length+1)+1)) := by
  let L:=x.input.length+1
  obtain ⟨n,t,r⟩:=x.source_fields
  have units : x.data.scan.units.length≤L := x.data.request.units_len.trans n
  have room : (records x.data.scan.units).length≤L*(2*L+1) := by
    rw [records_len]
    exact Nat.mul_le_mul units (by omega)
  have zero : 1≤L := by unfold L;omega
  change x.data.scan.bound≤16*(4*L+L*(2*L+1))
  unfold RawScan.bound
  omega

/-- Actual selected positive branch report to both complete raw clause
lists. Running time and every-prefix head radius are polynomial in the
report bytes, including the construction of flipped units and both lists. -/
theorem actual_join_poly (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c B b A a K e : ℕ, ∀ x : WinnerRaw k,
      let L:=x.input.length+1
      let R:=16*(4*L+L*(2*L+1))
      let P:=C*(L+R)^c
      let Q:=B*(12*L)^b
      let F:=K*(2*R+1)^e
      let price:=72*(R+1)+28*(A*(R+2)^a)+64
      ∃ t≤P+Q+1+F+L*price, ∃ W≤P+Q+F+price,
        FileCall.Returns Z o (Fields.word x.input) (Fields.word x.output) t W := by
  obtain ⟨Z,o,C,c,B,b,A,a,K,e,go⟩:=actual_join k
  refine ⟨Z,o,C,c,B,b,A,a,K,e,?_⟩
  intro x
  let y:=x.data.scan
  let L:=x.input.length+1
  let R:=16*(4*L+L*(2*L+1))
  let N:=y.rows.length
  let P:=C*(L+R)^c
  let Q:=B*(12*L)^b
  let F:=K*(2*R+1)^e
  let p:=C*(x.input.length+(y.state N).length+1)^c
  let q:=B*(x.data.input.length+1)^b
  let f:=K*((y.state 0).length+(y.state N).length+1)^e
  let T:=fun j=>A*((false::y.state j).length+1)^a
  let price:=72*(R+1)+28*(A*(R+2)^a)+64
  have room (i : ℕ) : (y.state i).length≤R := (y.state_bound i).trans x.collector_bound
  have tt (j : ℕ) (_:j<N) : T j≤A*(R+2)^a := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa only [List.length_cons] using Nat.add_le_add_right (room j) 2) _)
  have all := controller_tariff y.state T T N R (A*(R+2)^a) (fun j _=>room j) tt tt
  have n : N≤L := by
    obtain ⟨_,_,p⟩:=x.source_fields
    change (records y.rows).length≤L at p
    rw [records_len] at p
    have z : N≤N*(2*y.n+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left N (show 1≤2*y.n+1 by omega)
    exact z.trans p
  have sp : spent y.state T N≤L*price := all.1.trans (Nat.mul_le_mul_right _ n)
  have ra : spaceAt y.state T N≤price := all.2
  have p0 : p≤P := by
    have z := room N
    have l : x.input.length+1=L := rfl
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have q0 : q≤Q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x.request_len _)
  have f0 : f≤F := by
    have z := room 0
    have w := room N
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨u,hu,ret⟩:=go x
  change u≤p+q+1+f+spent y.state T N at hu
  refine ⟨u,?_,p+max q (max f (spaceAt y.state T N)),?_,ret⟩
  · change u≤P+Q+1+F+L*price
    omega
  · change p+max q (max f (spaceAt y.state T N))≤P+Q+F+price
    have bound : max q (max f (spaceAt y.state T N))≤Q+F+price :=
      max_le (by omega) (max_le (by omega) (by omega))
    omega

#print axioms actual_join_poly
end WinnerRaw
end ETHSharpOuter.SparseDfs.Flower
