import SharpFlowerCanonicalSourceRows
import SharpFlowerCanonicalSourceSem
import SharpFlowerResourcePoly

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalSource
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

local notation "🄿" => ResourcePoly.constant
local notation "🄻" => ResourcePoly.len
local infixl:65 " +ᵣ " => ResourcePoly.plus
local infixl:70 " *ᵣ " => ResourcePoly.times
local infixr:80 " ^ᵣ " => ResourcePoly.power

private theorem pair_lengthR (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

private theorem frame_len (w : Word) :
    (SharpUpper.Canonical.frame w).length=2*w.length+1 := by
  induction w with
  | nil=>rfl
  | cons b bs ih =>
    simp only [SharpUpper.Canonical.frame,List.length_cons,ih]
    omega

private theorem code_word_bound (xs : List ℕ) (n : ℕ) (all_ : ∀ z∈xs,z<2*n) :
    (SharpUpper.Canonical.encodeList SharpUpper.Canonical.unary xs).length≤xs.length*(4*n+4)+1 := by
  induction xs with
  | nil=>simp [SharpUpper.Canonical.encodeList]
  | cons a rest ih =>
    have u := all_ a (by simp)
    have v := ih (fun z hz=>all_ z (by simp [hz]))
    simp only [SharpUpper.Canonical.encodeList,List.length_cons,List.length_append,frame_len,
      SharpUpper.Canonical.unary,SharpUpper.Canonical.tally,List.length_replicate,List.length_nil]
    rw [Nat.add_mul,Nat.one_mul]
    omega

private def rowBound (n : ℕ) : ℕ := 2*(2*n*(4*n+4)+1)+2

private theorem row_bound (x : UnitsRequest) : (rowPiece x).length≤rowBound x.vars := by
  have b := code_word_bound (codes x) x.vars (codes_fit x)
  have q := Nat.mul_le_mul_right (4*x.vars+4) (codes_len x)
  unfold rowPiece encodeRow rowBound
  simp only [List.length_cons,frame_len]
  omega

theorem prefix_bound {n : ℕ} (s : List (Finset (Fin (2*n)))) :
    (prefix_ s).length≤s.length*rowBound n := by
  induction s with
  | nil=>simp [prefix_]
  | cons a rest ih =>
    unfold prefix_ at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have b := row_bound ⟨n,a⟩
    change (rowPiece ⟨n,a⟩).length ≤ rowBound n at b
    omega

theorem input_fields (x : BareRaw) :
    x.vars≤x.input.length+1 ∧ x.rows.length≤x.input.length+1 ∧ (records x.rows).length≤x.input.length+1 := by
  have m : x.rows.length≤(records x.rows).length := by
    rw [records_len]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.rows.length (show 1≤2*(2*x.vars)+1 by omega)
  simp only [BareRaw.input,pair_lengthR,tally,List.length_replicate]
  omega

theorem live_bound (x : BareRaw) (j : ℕ) :
    let S:=x.input.length+1
    (live x j).length≤16*(S+S*rowBound S+1) := by
  intro S
  obtain ⟨n,r,m⟩:=input_fields x
  have keep : (records (x.rows.drop j)).length≤S := by
    apply le_trans _ m
    rw [records_len,records_len,List.length_drop]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have grow : rowBound x.vars≤rowBound S := by
    have p := Nat.mul_le_mul (show 2*x.vars≤2*S by omega) (show 4*x.vars+4≤4*S+4 by omega)
    unfold rowBound
    omega
  have fit := (prefix_bound (x.rows.take j)).trans
    (Nat.mul_le_mul ((List.length_take_le' j x.rows).trans r) grow)
  simp only [live,pair_lengthR,tally,List.length_replicate]
  change (prefix_ (x.rows.take j)).length≤S*rowBound S at fit
  change x.vars≤S at n
  omega

/-- Polynomial sender stream, on genuine nonempty inputs. All growable
compiled words are bounded explicitly; no claim about the D evaluator. -/
theorem positive_poly :
    Nonempty (PolyRoutine {x : BareRaw // x.rows.isEmpty=false}
      (fun x=>x.val.input) (fun x=>SharpUpper.Canonical.source x.val.vars (codesRows x.val))) := by
  obtain ⟨D,d,A,a,K,e,B,b,go⟩:=nonempty_emit
  let S:=🄻
  let row:=🄿 2 *ᵣ (🄿 2 *ᵣ S *ᵣ (🄿 4 *ᵣ S +ᵣ 🄿 4) +ᵣ 🄿 1) +ᵣ 🄿 2
  let B' := 🄿 16 *ᵣ (S +ᵣ S *ᵣ row +ᵣ 🄿 1)
  let fixed:=🄿 K *ᵣ ((🄿 2 *ᵣ B' +ᵣ 🄿 1) ^ᵣ e)
  let price:=🄿 72 *ᵣ (B' +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ (🄿 A *ᵣ ((B' +ᵣ 🄿 2) ^ᵣ a)) +ᵣ 🄿 64
  let extra:=🄿 B *ᵣ ((S +ᵣ B') ^ᵣ b)
  let cap:=extra +ᵣ fixed +ᵣ S *ᵣ price
  refine ⟨⟨⟨D,d⟩,cap,?_⟩⟩
  intro y
  let x := y.val
  let L:=x.input.length+1
  let Q:=B'.eval L
  let N:=x.rows.length
  let T:=fun j=>A*((false::live x j).length+1)^a
  let F:=K*((live x 0).length+(live x N).length+1)^e
  let G:=B*(x.input.length+(live x N).length+1)^b
  have pos : 0<N := Nat.pos_of_ne_zero (fun h=>by
    have z : x.rows.isEmpty=true := List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp h)
    rw [y.prop] at z
    contradiction)
  have room (j : ℕ) : (live x j).length≤Q := live_bound x j
  have price_b (j : ℕ) (_:j<N) : T j≤A*(Q+2)^a := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa only [List.length_cons] using Nat.add_le_add_right (room j) 2) _)
  have calc_:=controller_tariff (live x) T T N Q (A*(Q+2)^a) (fun j _=>room j) price_b price_b
  have n : N≤L := (input_fields x).2.1
  have p : 1≤L := by unfold L;omega
  have fx : F≤fixed.eval L := by
    have a := room 0
    have b := room N
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change _≤2*Q+1;omega) _)
  have gx : G≤extra.eval L := by
    have h := room N
    have eq : x.input.length+1=L := rfl
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change _≤L+Q;omega) _)
  have step_time : spent (live x) T N≤L*price.eval L := calc_.1.trans (Nat.mul_le_mul_right _ n)
  have step_room : spaceAt (live x) T N≤price.eval L := calc_.2
  have pos' : price.eval L≤L*price.eval L := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (price.eval L) p
  obtain ⟨t,ht,ret⟩:=go x pos
  change t≤G+F+spent (live x) T N at ht
  refine ⟨t,?_,G+max F (spaceAt (live x) T N),?_,ret⟩
  · change t≤extra.eval L+fixed.eval L+L*price.eval L
    omega
  · change G+max F (spaceAt (live x) T N)≤extra.eval L+fixed.eval L+L*price.eval L
    have h : max F (spaceAt (live x) T N)≤fixed.eval L+L*price.eval L :=
      max_le (by omega) (by omega)
    omega

private theorem marker :
    Prints BareRaw.input (fun x=>x.rows.isEmpty::x.input) := by
  let s:=BareRaw.input
  have raw : Prints s (fun x=>records x.rows) := snd_ _ _
  have bit : Prints s (fun x=>[x.rows.isEmpty]) := by
    apply (raw.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    cases x.rows with
    | nil=>rfl
    | cons a as=>
      change (if (Fields.unary (bits a).length ++ (bits a ++ records as)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  exact bit.append (copy s)

/-- The actual byte-exact sender source for both empty and nonempty
literal-mask lists. Negative-before-positive is the sender code order. -/
theorem actual_poly :
    Nonempty (PolyRoutine BareRaw BareRaw.input
      (fun x=>SharpUpper.Canonical.source x.vars (codesRows x))) := by
  obtain ⟨D⟩:=positive_poly
  let Absent:={x : BareRaw // x.rows.isEmpty=true}
  let s:=fun x : Absent=>x.val.input
  have t : Prints s (fun x=>tally x.val.vars) := fst_ _ _
  have bare : Prints s (fun x=>SharpUpper.Canonical.source x.val.vars (codesRows x.val)) := by
    apply (t.append (constant s [false,false])).congr
    intro x
    have q := List.isEmpty_iff.mp x.prop
    rw [source_eq,q]
    simp only [prefix_,List.flatMap_nil,List.append_assoc,List.singleton_append,List.nil_append]
  obtain ⟨E⟩:=PolyRoutine.of_prints bare
  exact PolyRoutine.of_marked (fun a : BareRaw=>a.rows.isEmpty) marker E D

theorem source_len (x : BareRaw) :
    (SharpUpper.Canonical.source x.vars (codesRows x)).length+1≤256*(x.input.length+1)^3 := by
  let S:=x.input.length+1
  obtain ⟨v,r,_⟩:=input_fields x
  change x.vars≤S at v
  change x.rows.length≤S at r
  have one : 1≤S := by unfold S;omega
  have mul := Nat.mul_le_mul (show 2*x.vars≤2*S by omega) (show 4*x.vars+4≤8*S by omega)
  have eq : (2*S)*(8*S)=16*S^2 := by ring
  rw [eq] at mul
  have square : 1≤S^2 := Nat.pow_pos one
  have rr : rowBound x.vars≤64*S^2 := by
    unfold rowBound
    omega
  have cost : (prefix_ x.rows).length≤S*(64*S^2) :=
    (prefix_bound x.rows).trans (Nat.mul_le_mul r rr)
  have Slarge : S≤S*(64*S^2) := by
    exact Nat.le_mul_of_pos_right S (by positivity)
  have Sl : 64≤S*(64*S^2) := by
    have z : 64 ≤ 64*S^2 := by omega
    exact z.trans (Nat.le_mul_of_pos_left _ (by omega))
  change (SharpUpper.Canonical.source x.vars (codesRows x)).length+1≤256*S^3
  rw [source_eq,show 256*S^3=4*(S*(64*S^2)) by ring]
  simp only [List.length_append,List.length_singleton,tally,List.length_replicate]
  omega

#print axioms source_len
#print axioms actual_poly
end ETHSharpOuter.SparseDfs.Flower.CanonicalSource



