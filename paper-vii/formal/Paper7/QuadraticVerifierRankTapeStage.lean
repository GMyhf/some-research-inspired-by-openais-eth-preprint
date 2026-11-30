import Paper7.QuadraticVerifierRankTape
import Paper7.QuadraticVerifierRankEchelon

/-! Gaussian elimination on serialized one-bit coefficient records.
Counts in this module are reads and writes of payload bits and the XOR
combining the two directions of a mixed coefficient. -/

namespace Paper7.QuadraticVerifier.RankReduction.Tape

def probeCost (n : ℕ) := 2*polyCells n+1
def additionCost (n : ℕ) := 3*polyCells n

def seekTape (row : List Bool) : List (Col n) → Option (Col n) × ℕ
  | [] => (none,0)
  | c::cs =>
    let v := mixedBit c row
    if v.1 then (some c,v.2) else
      let next := seekTape row cs
      (next.1,v.2+next.2)

theorem seekTape_exact (q : Poly n) (cs : List (Col n)) :
    (seekTape (encode q) cs).1=(seek q cs).1 ∧
    (seekTape (encode q) cs).2≤(seek q cs).2*probeCost n := by
  induction cs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons c cs ih =>
    obtain ⟨eq,bound⟩ := mixedBit_exact q c
    change _≤probeCost n at bound
    rcases field_zero_or_one (mixed q c) with z | one
    · have b : (mixedBit c (encode q)).1=false := eq.trans (by rw [z]; rfl)
      simp only [seekTape,b,Bool.false_eq_true,if_false,seek,z,if_pos,ih.1,true_and,Nat.add_mul,one_mul]
      omega
    · have b : (mixedBit c (encode q)).1=true := eq.trans (by rw [one]; rfl)
      have ne : mixed q c≠0 := by rw [one]; decide
      simpa [seekTape,b,seek,ne] using bound

def clearTape (c : Col n) (p : List Bool) : List (List Bool) → List (List Bool) × ℕ
  | [] => ([],0)
  | q::qs =>
    let later := clearTape c p qs
    let v := mixedBit c q
    if v.1 then
      let sum := addBits q p
      (sum.1::later.1,v.2+sum.2+later.2)
    else (q::later.1,v.2+later.2)

theorem clearTape_exact (c : Col n) (p : Poly n) (qs : List (Poly n)) :
    (clearTape c (encode p) (qs.map encode)).1=(clearRows c p qs).1.map encode ∧
    (clearTape c (encode p) (qs.map encode)).2≤qs.length*probeCost n+(clearRows c p qs).2*additionCost n := by
  induction qs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons q qs ih =>
    obtain ⟨eq,bound⟩ := mixedBit_exact q c
    change _≤probeCost n at bound
    rcases field_zero_or_one (mixed q c) with z | one
    · have b : (mixedBit c (encode q)).1=false := eq.trans (by rw [z]; rfl)
      simp only [List.map_cons,clearTape,b,Bool.false_eq_true,if_false,clearRows,z,if_pos,
        List.length_cons,Nat.add_mul,one_mul,ih.1,true_and]
      omega
    · have b : (mixedBit c (encode q)).1=true := eq.trans (by rw [one]; rfl)
      have ne : mixed q c≠0 := by rw [one]; decide
      simp only [List.map_cons,clearTape,b,if_pos,clearRows,ne,if_false,addBits_exact,
        List.length_cons,Nat.add_mul,one_mul,ih.1,true_and]
      unfold additionCost at *
      omega

structure StageReport where
  quad : List (List Bool)
  lin : List (List Bool)
  bits : ℕ

def gaussTapeAux (n : ℕ) : ℕ → List (List Bool) → StageReport
  | 0,_ => ⟨[],[],0⟩
  | _+1,[] => ⟨[],[],0⟩
  | k+1,p::qs =>
    let s := seekTape p (columns n)
    match s.1 with
    | none =>
      let R := gaussTapeAux n k qs
      ⟨R.quad,p::R.lin,s.2+R.bits⟩
    | some c =>
      let t := clearTape c p qs
      let R := gaussTapeAux n k t.1
      ⟨p::R.quad,R.lin,s.2+t.2+R.bits⟩

structure Matches {n : ℕ} {source : List (Poly n)} (g : StageReport) (r : Echelon source) : Prop where
  quad : g.quad=r.quad.map encode
  lin : g.lin=r.lin.map encode
  bits : g.bits≤r.tests*probeCost n+r.additions*additionCost n

theorem gaussTapeAux_exact (fuel : ℕ) (qs : List (Poly n)) (cap : qs.length≤fuel) :
    Matches (gaussTapeAux n fuel (qs.map encode)) (echelonAux fuel qs cap) := by
  induction fuel generalizing qs with
  | zero =>
    cases qs with
    | nil => exact ⟨rfl,rfl,Nat.zero_le _⟩
    | cons p ps => simp at cap
  | succ k ih =>
    cases qs with
    | nil => exact ⟨rfl,rfl,Nat.zero_le _⟩
    | cons p qs =>
      have shorter : qs.length≤k := by simpa using cap
      obtain ⟨picked,bound⟩ := seekTape_exact p (columns n)
      match hp : (seek p (columns n)).1 with
      | none =>
        have child := ih qs shorter
        simp only [List.map_cons,gaussTapeAux,picked,hp,echelonAux]
        split
        · exact ⟨child.quad,congrArg (List.cons _) child.lin,by
            dsimp only; rw [Nat.add_mul]; linarith only [bound,child.bits]⟩
        · next c hc => rw [hp] at hc; contradiction
      | some c =>
        let tail := (clearRows c p qs).1
        have tailCap : tail.length≤k := by simpa [tail,clearRows_eq] using shorter
        have child := ih tail tailCap
        obtain ⟨cleared,price⟩ := clearTape_exact c p qs
        simp only [List.map_cons,gaussTapeAux,picked,hp,cleared,echelonAux]
        split
        · next hc => rw [hp] at hc; contradiction
        · next j hj =>
            have same : c=j := Option.some.inj (hp.symm.trans hj)
            subst j
            exact ⟨congrArg (List.cons _) child.quad,child.lin,by
              dsimp only; simp only [Nat.add_mul]; dsimp only [tail] at child
              linarith only [bound,price,child.bits]⟩

def gaussTape (n : ℕ) (rows : List (List Bool)) := gaussTapeAux n rows.length rows

theorem gaussTape_exact (qs : List (Poly n)) :
    Matches (gaussTape n (qs.map encode)) (echelon qs) := by
  simpa only [gaussTape,echelon,List.length_map] using gaussTapeAux_exact qs.length qs le_rfl

theorem gaussTape_cost (qs : List (Poly n)) :
    (gaussTape n (qs.map encode)).bits≤
      qs.length*(n*n+qs.length)*(2*polyCells n+1)+qs.length^2*(3*polyCells n) := by
  exact (gaussTape_exact qs).bits.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (echelon qs).tests_le) (Nat.mul_le_mul_right _ (echelon qs).additions_le))

end Paper7.QuadraticVerifier.RankReduction.Tape

#print axioms Paper7.QuadraticVerifier.RankReduction.Tape.gaussTape_exact
#print axioms Paper7.QuadraticVerifier.RankReduction.Tape.gaussTape_cost
