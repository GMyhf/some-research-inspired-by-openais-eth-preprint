import Paper7.QuadraticVerifierRankTapeActions

/-! The rank preprocessor run directly on Boolean payload records.
All passes terminate by decreasing the input dimension. The emitted
final rows are exactly those used by the existing character counter. -/

namespace Paper7.QuadraticVerifier.RankReduction.Tape

abbrev FinalRows := Option (ℕ × List (List Bool))
abbrev Run := FinalRows × ℕ

def summary {n : ℕ} {qs : List (Poly n)} : Result qs → FinalRows
  | .inconsistent _ => none
  | .reduced d rows _ _ _ _ _ _ _ _ => some (d,rows.map encode)

def runStage (n : ℕ) (rows : List (List Bool)) (more : List Bool → Fin n → Run) : Run :=
  let g := gaussTape n rows
  let t := inspectTape n g.lin
  let child := match t.1 with
    | .done => (some (n,g.quad),0)
    | .stop => (none,0)
    | .solve q p => more q p
  (child.1,g.bits+t.2+child.2)

def run : (n : ℕ) → List (List Bool) → Run
  | 0,rows => runStage 0 rows (fun _ p => Fin.elim0 p)
  | n+1,rows => runStage (n+1) rows (fun a p =>
      let s := substituteList a p rows
      let child := run n s.1
      (child.1,s.2+child.2))

def gaussBudget (n s : ℕ) := s*(n*n+s)*probeCost n+s^2*additionCost n
def firstBudget (n s : ℕ) := gaussBudget n s+s*inspectBudget n
def entireStage (n s : ℕ) := firstBudget n s+s*(polyCells n*(8*(polyCells n+1)+1))

theorem runStage_exact (qs : List (Poly n))
    (step : ∀ (q : Poly n) (p : Fin n), (affinePart q).l p=1 →
      (∀x,Holds qs x → (affinePart q).eval x=0) → Result qs)
    (more : List Bool → Fin n → Run) (budget : ℕ)
    (next : ∀q p h z,(more (encode q) p).1=summary (step q p h z))
    (price : ∀(q : Poly n) (p : Fin n),(more (encode q) p).2≤budget) :
    (runStage n (qs.map encode) more).1=summary (stage qs step) ∧
    (runStage n (qs.map encode) more).2≤firstBudget n qs.length+budget := by
  let R := echelon qs
  have g := gaussTape_exact qs
  obtain ⟨tagEq,iPrice⟩ := inspectTape_exact R.lin R.affine
  have gPrice := gaussTape_cost qs
  change _≤gaussBudget n qs.length at gPrice
  have len : R.lin.length≤qs.length := by have := R.lengths; omega
  have up := Nat.mul_le_mul_right (inspectBudget n) len
  dsimp only [runStage]
  rw [g.lin,tagEq,g.quad]
  dsimp only [stage]
  simp only [← show R=echelon qs from rfl]
  cases ha : inspect R.lin R.affine with
  | done done =>
    refine ⟨rfl,?_⟩
    dsimp only [tag]
    unfold firstBudget
    omega
  | stop bad =>
    refine ⟨rfl,?_⟩
    dsimp only [tag]
    unfold firstBudget
    omega
  | solve q p mem hit =>
    refine ⟨next q p hit _,?_⟩
    dsimp only [tag]
    unfold firstBudget
    have bound := price q p
    omega

theorem summary_extend (qs : List (Poly (n+1))) (h : Affine (n+1)) (p : Fin (n+1))
    (hit : h.l p=1) (need : ∀x,Holds qs x → h.eval x=0) (child : Result (qs.map (replace h p))) :
    summary (extend qs h p hit need child)=summary child := by cases child <;> rfl

theorem stage_mono (n s : ℕ) : entireStage n s≤entireStage (n+1) s := by
  unfold entireStage firstBudget gaussBudget inspectBudget probeCost additionCost polyCells
  gcongr <;> omega

theorem run_exact (n : ℕ) (qs : List (Poly n)) :
    (run n (qs.map encode)).1=summary (reduce n qs) ∧
    (run n (qs.map encode)).2≤(n+1)*entireStage n qs.length := by
  induction n with
  | zero =>
    obtain ⟨eq,cost⟩ := runStage_exact qs (fun _ p => Fin.elim0 p)
      (fun _ p => Fin.elim0 p) 0 (fun _ p => Fin.elim0 p) (fun _ p => Fin.elim0 p)
    refine ⟨eq,?_⟩
    change (runStage 0 (qs.map encode) _).2≤(0+1)*entireStage 0 qs.length
    calc
      _ ≤ firstBudget 0 qs.length := by simpa only [Nat.add_zero] using cost
      _ ≤ _ := by simp [entireStage]
  | succ n ih =>
    let W := qs.map encode
    let more (a : List Bool) (p : Fin (n+1)) : Run :=
      let s := substituteList a p W
      let sub := run n s.1
      (sub.1,s.2+sub.2)
    let next (q : Poly (n+1)) (p : Fin (n+1)) (h : (affinePart q).l p=1)
        (z : ∀x,Holds qs x → (affinePart q).eval x=0) : Result qs :=
      extend qs (affinePart q) p h z (reduce n (qs.map (replace (affinePart q) p)))
    let sb := qs.length*(polyCells (n+1)*(8*(polyCells (n+1)+1)+1))
    let bound := sb+(n+1)*entireStage n qs.length
    have same (q : Poly (n+1)) (p : Fin (n+1)) (h z) : (more (encode q) p).1=summary (next q p h z) := by
      dsimp only [more,W,next]
      rw [summary_extend,(substituteList_exact q p qs).1]
      exact (ih _).1
    have price (q : Poly (n+1)) (p : Fin (n+1)) : (more (encode q) p).2≤bound := by
      obtain ⟨sameRows,sprice⟩ := substituteList_exact q p qs
      dsimp only [more,W]
      rw [sameRows]
      have cprice := (ih (qs.map (replace (affinePart q) p))).2
      rw [List.length_map] at cprice
      apply Nat.add_le_add _ cprice
      apply sprice.trans
      dsimp only [sb,outputBudget]
      gcongr
      unfold polyCells
      nlinarith
    obtain ⟨eq,cost⟩ := runStage_exact qs next more bound same price
    refine ⟨eq,?_⟩
    apply cost.trans
    unfold bound
    have monotone := Nat.mul_le_mul_left (n+1) (stage_mono n qs.length)
    change firstBudget (n+1) qs.length+(sb+_)≤(n+1+1)*(firstBudget (n+1) qs.length+sb)
    change (n+1)*entireStage n qs.length≤(n+1)*(firstBudget (n+1) qs.length+sb) at monotone
    calc
      _ = (n+1)*entireStage n qs.length+(firstBudget (n+1) qs.length+sb) := by omega
      _ ≤ (n+1)*(firstBudget (n+1) qs.length+sb)+(firstBudget (n+1) qs.length+sb) := Nat.add_le_add_right monotone _
      _ = _ := (Nat.succ_mul _ _).symm

end Paper7.QuadraticVerifier.RankReduction.Tape

#print axioms Paper7.QuadraticVerifier.RankReduction.Tape.run_exact
