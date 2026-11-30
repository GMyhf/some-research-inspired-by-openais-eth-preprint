import SharpFlowerFullBitmap
import SharpFlowerLocalPolynomial

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace BitmapInput
variable {k : ℕ}
def bound (x : BitmapInput k) : ℕ :=
  16*(x.cap+x.slots+(records x.rows).length+1)

theorem state_bound (x : BitmapInput k) (i : ℕ) (h:i≤x.cap) :
    (x.state i).length≤x.bound := by
  simp only [state,retained,bound,pair_length,tally,List.length_replicate,writtenBits,
    List.length_map,List.length_range]
  omega

theorem q_bound (x : BitmapInput k) (i : ℕ) (h:i<x.cap) (j : ℕ) :
    ((x.stage i h).lane.query.live j).length≤x.bound := by
  have small_ : (records (x.rows.drop j)).length≤(records x.rows).length := by
    rw [records_len,records_len,List.length_drop]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  change (laneState (heart k ⟨i,x.slots⟩) (x.rows.drop j)
    (decide (heart k ⟨i,x.slots⟩∈x.rows.take j))).length≤_
  simp only [laneState,pair_length,bits,List.length_ofFn,List.length_singleton,bound]
  omega

theorem lane_bound (x : BitmapInput k) (i : ℕ) (h:i<x.cap) :
    ((x.stage i h).lane.input).length≤x.bound := by
  change (pair (pair (tally i) (tally x.slots)) (records x.rows)).length≤_
  simp only [pair_length,tally,List.length_replicate,bound]
  omega

end BitmapInput

/-- Actual polynomial full radix emitter from a nonempty compact row file.
A real membership pass runs for each rank; both nested loop tariffs and
all intermediate stored row and lane lengths enter the bound. -/
theorem actual_bitmap_poly (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e C c P p L l J u : ℕ, ∀ x : BitmapInput k,
      let B:=x.bound
      let inner:=72*(B+1)+28*(A*(B+2)^a)+64
      let lane:=C*(2*B+1)^c+K*(2*B+1)^e+(x.rows.length+1)*inner
      let one:=P*(B+3)^p+lane
      let price:=72*(B+1)+28*one+64
      let fixed:=L*(2*B+1)^l
      let post:=J*(2*B+1)^u
      ∃ t≤post+fixed+x.cap*price, ∃ R≤post+fixed+price,
        FileCall.Returns Z o (Fields.word x.compact) (Fields.word (x.writtenBits x.cap)) t R := by
  classical
  obtain ⟨D,d,C,c,A,a,K,e,go⟩ := BitmapLane.actual_lane k
  obtain ⟨E,f,P,p,step⟩ := callback (BitmapStage.prep k) (BitmapStage.after_ k) D d
  obtain ⟨F,g,L,l,loop_⟩ := original E f
  obtain ⟨Z,o,J,u,finish⟩ := callback (bitmap_boot k) (bitmap_projection k) F g
  refine ⟨Z,o,A,a,K,e,C,c,P,p,L,l,J,u,?_⟩
  intro x
  let B:=x.bound
  let N:=x.cap
  let m:=x.rows.length
  let inner:=72*(B+1)+28*(A*(B+2)^a)+64
  let lane:=C*(2*B+1)^c+K*(2*B+1)^e+(m+1)*inner
  let one:=P*(B+3)^p+lane
  let price:=72*(B+1)+28*one+64
  let fixed:=L*(2*B+1)^l
  let post:=J*(2*B+1)^u
  have each (j : ℕ) (h:j<N) :
      ∃ t≤one, ∃ W≤one, FileCall.Returns E f (Fields.word (false::x.state j))
        (Fields.word (decide (N≤j+1)::x.state (j+1))) t W := by
    let s := x.stage j h
    let q := s.lane.query
    let T := fun i=>A*((false::q.live i).length+1)^a
    let pre := P*(s.input.length+s.lane.output.length+1)^p
    let localC := C*(s.lane.input.length+(q.live m).length+1)^c
    let localK := K*((q.live 0).length+(q.live m).length+1)^e
    have room (i : ℕ) : (q.live i).length≤B := x.q_bound j h i
    have tick (i : ℕ) (_:i<m) : T i≤A*(B+2)^a := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa only [List.length_cons] using Nat.add_le_add_right (room i) 2) _)
    have both := controller_tariff q.live T T m B (A*(B+2)^a) (fun i _=>room i) tick tick
    have spent_ : spent q.live T m≤m*inner := both.1
    have rad_ : spaceAt q.live T m≤ inner := both.2
    have grows : inner≤(m+1)*inner := by rw [Nat.add_mul,Nat.one_mul]; omega
    have gt : m*inner≤(m+1)*inner := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have qb : localC≤C*(2*B+1)^c := by
      have t := x.lane_bound j h
      have v := room m
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change s.lane.input.length≤B at t;omega) _)
    have qf : localK≤K*(2*B+1)^e := by
      have t := room 0
      have v := room m
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have pb : pre≤P*(B+3)^p := by
      have t := x.state_bound j h.le
      have eq := (x.stage_exact j h).1
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        change s.input=false::x.state j at eq
        rw [eq,List.length_cons]
        simp only [BitmapLane.output,List.length_singleton]
        omega) _)
    obtain ⟨u,hu,ret⟩ := go s.lane
    obtain ⟨v,hv,vret⟩ := step s u _ ret
    change u≤localC+localK+spent q.live T m at hu
    change v≤pre+u at hv
    have in_ : s.input=false::x.state j := (x.stage_exact j h).1
    have out : s.output=decide (N≤j+1)::x.state (j+1) := (x.stage_exact j h).2
    change FileCall.Returns E f (Fields.word s.input) (Fields.word s.output) v
      (pre+(localC+max localK (spaceAt q.live T m))) at vret
    rw [in_,out] at vret
    refine ⟨v,?_,pre+(localC+max localK (spaceAt q.live T m)),?_,vret⟩
    · unfold one lane
      omega
    · have hh : max localK (spaceAt q.live T m)≤K*(2*B+1)^e+(m+1)*inner :=
        max_le (by omega) (by omega)
      unfold one lane
      omega
  -- The certified ordinary run invokes the exact step selected above.
  let T (j : ℕ) := if h:j<N then (each j h).choose else 0
  let W (j : ℕ) := if h:j<N then (each j h).choose_spec.2.choose else 0
  have cert : Runs E f N x.state T W (fun j=>decide (N≤j)) := by
    refine ⟨by simp [N,x.cap_pos.ne'],by simp,?_⟩
    intro j h
    exact ⟨by simp [Nat.not_le_of_lt h],by
      simpa only [T,W,dif_pos h] using (each j h).choose_spec.2.choose_spec.2⟩
  have tariffT (j : ℕ) (h:j<N) : T j≤one := by simpa only [T,dif_pos h] using (each j h).choose_spec.1
  have tariffW (j : ℕ) (h:j<N) : W j≤one := by simpa only [W,dif_pos h] using (each j h).choose_spec.2.choose_spec.1
  have xx := controller_tariff x.state T W N B one x.state_bound tariffT tariffW
  let boot := L*((x.state 0).length+(x.state N).length+1)^l
  let finishCost := J*(x.compact.length+(x.state N).length+1)^u
  have y0 := x.state_bound 0 (Nat.zero_le _)
  have yN := x.state_bound N le_rfl
  have bootb : boot≤fixed := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have cb : x.compact.length≤B := by
    simp only [BitmapInput.compact,pair_length,tally,List.length_replicate,B,BitmapInput.bound]
    omega
  have postb : finishCost≤post := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨v,hv,r1⟩ := loop_ N x.state T W _ cert
  obtain ⟨z,hz,r2⟩ := finish x v _ r1
  change v≤boot+spent x.state T N at hv
  change z≤finishCost+v at hz
  have paid : spent x.state T N≤N*price := xx.1
  have room : spaceAt x.state W N≤price := xx.2
  refine ⟨z,?_,finishCost+max boot (spaceAt x.state W N),?_,r2⟩
  · change z≤post+fixed+N*price
    omega
  · change finishCost+max boot (spaceAt x.state W N)≤post+fixed+price
    have r : max boot (spaceAt x.state W N)≤fixed+price := max_le (by omega) (by omega)
    omega

#print axioms actual_bitmap_poly
end ETHSharpOuter.SparseDfs.Flower
