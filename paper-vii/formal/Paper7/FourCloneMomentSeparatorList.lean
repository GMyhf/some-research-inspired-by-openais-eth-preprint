import Paper7.FourCloneMomentBaselineDecode

/-! Construct each denominator-cleared Vandermonde row by repeated
multiplication of its coefficient list by X-j. The explicitly
initialized array grows by a single cell at each step, and all
coefficient heights are bounded along the whole computation. -/
noncomputable section
namespace Paper7.FourCloneMoment.SeparatorList
open Polynomial
open scoped Polynomial BigOperators
def poly:List ℤ→ℤ[X]
  | []=>0
  | c::cs=>C c+X*poly cs
def linear (j prev:ℤ):List ℤ→List ℤ
  | []=>[prev]
  | c::cs=>(prev-j*c)::linear j c cs
def rows:List ℤ→List ℤ
  | []=>[1]
  | c::cs=>linear c 0 (rows cs)
theorem length_linear (j prev:ℤ) (cs:List ℤ):(linear j prev cs).length=cs.length+1:=by
  induction cs generalizing prev with
  | nil=>rfl
  | cons c cs ih=>simp [linear,ih]
theorem length_rows (xs:List ℤ):(rows xs).length=xs.length+1:=by
  induction xs with
  | nil=>rfl
  | cons c cs ih=>simp [rows,length_linear,ih]
theorem linear_poly (j prev:ℤ) (cs:List ℤ):poly (linear j prev cs)=C prev+(X-C j)*poly cs:=by
  induction cs generalizing prev with
  | nil=>simp [linear,poly]
  | cons c cs ih=>simp only [linear,poly,ih,map_sub,map_mul];ring
theorem product (xs:List ℤ):poly (rows xs)=(xs.map (fun j=>X-C j)).prod:=by
  induction xs with
  | nil=>simp [rows,poly]
  | cons c cs ih=>simp [rows,linear_poly,ih]
theorem coefficient (cs:List ℤ) (k:ℕ):(poly cs).coeff k=cs[k]?.getD 0:=by
  induction cs generalizing k with
  | nil=>simp [poly]
  | cons c cs ih=>cases k with
    | zero=>simp [poly]
    | succ k=>simp only [poly,coeff_add,coeff_C,coeff_X_mul,ih,List.getElem?_cons_succ,if_neg (Nat.succ_ne_zero k),zero_add]
def keys {d:ℕ} (coord:Fin d→ℕ) (i:Fin d):List ℤ:=(Finset.univ.erase i).toList.map (fun j=>(coord j:ℤ))
theorem keys_size {d:ℕ} (coord:Fin d→ℕ) (i:Fin d):(keys coord i).length=d-1:=by simp [keys]
theorem actual {d:ℕ} (coord:Fin d→ℕ) (i:Fin d):poly (rows (keys coord i))=separator coord i:=by
  rw [product,keys,List.map_map,separator,Finset.prod_map_toList];rfl
def applyRow {d:ℕ} (coord:Fin d→ℕ) (i:Fin d) (data:Fin d→ℤ):ℤ:=
  let co:=rows (keys coord i);∑b:Fin d,co[b.val]?.getD 0*data b
theorem equals {d:ℕ} (coord:Fin d→ℕ) (i:Fin d) (data:Fin d→ℤ):applyRow coord i data=interpolate coord i data:=by
  unfold applyRow interpolate;rw [←actual coord i];simp_rw [coefficient]
theorem max_step {L B:ℕ} (j prev:ℤ) (cs:List ℤ) (small:j.natAbs≤L) (within:prev.natAbs≤B) (bound:∀c∈cs,Int.natAbs c≤B):
    ∀c∈linear j prev cs,Int.natAbs c≤(L+1)*B:=by
  induction cs generalizing prev with
  | nil=>intro c h;have eq_:c=prev:=by simpa [linear] using h
         rw [eq_];exact within.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  | cons c cs ih=>
    have jlim:(j*c).natAbs≤L*B:=by rw [Int.natAbs_mul];exact Nat.mul_le_mul small (bound c (List.mem_cons_self ..))
    have step:=(Int.natAbs_sub_le prev (j*c)).trans (Nat.add_le_add within jlim)
    intro w hw;rcases List.mem_cons.mp hw with rfl|tail
    · exact step.trans_eq (by ring)
    · exact ih c (bound c (List.mem_cons_self ..)) (fun z hz=>bound z (List.mem_cons_of_mem _ hz)) _ tail
theorem max_rows {L:ℕ} (xs:List ℤ) (small:∀j∈xs,Int.natAbs j≤L):
    ∀c∈rows xs,Int.natAbs c≤(L+1)^xs.length:=by
  induction xs with
  | nil=>simp [rows]
  | cons j js ih=>
    intro c h
    have r:=max_step (B:=(L+1)^js.length) j 0 (rows js) (small j (List.mem_cons_self ..)) (Nat.zero_le _)
      (ih (fun v hv=>small v (List.mem_cons_of_mem _ hv))) c h
    simpa only [List.length_cons,pow_succ',Nat.add_one] using r
def operations:List ℤ→ℕ
  | []=>1
  | _::js=>operations js+3*(rows js).length+2
theorem bounded (xs:List ℤ):operations xs≤5*(xs.length+1)^2:=by
  induction xs with
  | nil=>decide
  | cons c cs ih=>rw [operations,length_rows,List.length_cons];nlinarith
end Paper7.FourCloneMoment.SeparatorList
#print axioms Paper7.FourCloneMoment.SeparatorList.equals
#print axioms Paper7.FourCloneMoment.SeparatorList.max_rows
#print axioms Paper7.FourCloneMoment.SeparatorList.bounded
