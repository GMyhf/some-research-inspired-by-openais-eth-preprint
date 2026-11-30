import Paper7.MainUniformSignedLiteral
import Paper7.NativeValueTotalFile
import NativeCoefficientWords

/-! A physical, polynomial-time binary postprocessor for the four-category
jet. The only large data read are words of the indicated lengths. No tallies
are formed for counts, transfer-matrix entries, powers, sums, or products.
The incoming low coefficient is signed-extended at its proved exact range. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Paper7.DiagonalClockAudit.HistogramPostprocessor

open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open DiagonalCompose
open FinitePrecision (Word)
open scoped BigOperators

abbrev Cells {α:Type} (B:α→ℕ) := Σ x:α, Fin (B x ^ 4)
def rowSrc {α:Type} (s:α→Files.Word) (B:α→ℕ) (z:Cells B) :=
  Files.pair (s z.1) (tally z.2.val)

/-- The exponent is an address digit, never an exponentially large
coefficient. The width multiplication and bounded-loop state are charged. -/
theorem wordPower {A:Type} (s:A→Files.Word) (w n:A→ℕ) (x:A→ℤ)
    (wpos:∀z,0<w z) (width:N s w) (num:N s n) (base:Words.Out s w x) :
    Words.Out s w (fun z=>x z ^ n z) := by
  let r := fun q:Σz,Fin (n z+1)=>Files.pair (s q.1) (tally q.2.val)
  let f := fun (z:A) (i:Fin (n z+1)) => if i.val=0 then (1:ℤ) else x z
  have first : Computes r (s∘Sigma.fst) := (copy r).computes.first
  have index : N r (fun q=>q.2.val) := (copy r).computes.second
  have wr := first.then_ (width.reindex Sigma.fst)
  have one := Taylor.one_ r (w∘Sigma.fst) (fun q=>wpos q.1) wr
  have many := first.then_ (base.reindex Sigma.fst)
  have item : Words.Out r (w∘Sigma.fst) (fun q=>f q.1 q.2) := by
    apply (Loops.choose (equals index (const r 0)) one many).congr
    intro q
    simp only [f,decide_eq_true_eq]
    split_ifs <;> rfl
  apply (Words.Fold.apply_ s w (fun z=>n z+1) f true wpos (fun _=>Nat.succ_pos _)
    width (plus num (const s 1)) item).congr
  intro z; dsimp only
  simp [Fin.prod_univ_succ,f]

def entry (d:ℕ) (k:Fin 4) : ℤ :=
  ![(PermissionUniversalPath.mat^d) false false,(PermissionUniversalPath.mat^d) false true,
     (PermissionUniversalPath.mat^d) true false,(PermissionUniversalPath.mat^d) true true] k

theorem matrix {A:Type} (s:A→Files.Word) (w d:A→ℕ) (k:Fin 4)
    (width:WordClass.Physical.Num s w) (depth:WordClass.Physical.Num s d) :
    Words.Out s w (fun z=>entry (d z) k) := by
  fin_cases k
  · exact (CoefficientWords.matrix_branch s w d (fun _=>false) (fun _=>false) width depth
      (constant s [false,false])).computes
  · exact (CoefficientWords.matrix_branch s w d (fun _=>false) (fun _=>true) width depth
      (constant s [false,true])).computes
  · exact (CoefficientWords.matrix_branch s w d (fun _=>true) (fun _=>false) width depth
      (constant s [true,false])).computes
  · exact (CoefficientWords.matrix_branch s w d (fun _=>true) (fun _=>true) width depth
      (constant s [true,true])).computes

def digit (B i:ℕ) (k:Fin 4) := i / B^k.val % B
def weighted (B d:ℕ) (v:Fin (B^4)→ℤ) :=
  ∑ i : Fin (B^4), v i * ∏ k : Fin 4, entry d k ^ digit B i.val k

theorem digitFile {A:Type} (s:A→Files.Word) (B i:A→ℕ) (k:Fin 4)
    (pos:∀z,0<B z) (rad:N s B) (index:N s i) :
    N s (fun z=>digit (B z) (i z) k) :=
  rem_ (quot index (timesPower k.val rad) (fun z=>Nat.pow_pos (pos z))) rad pos

private theorem oneTerm {A:Type} (s:A→Files.Word) (w B d i:A→ℕ)
    (val_:A→ℤ) (wp:∀z,0<w z) (bp:∀z,0<B z)
    (width:WordClass.Physical.Num s w) (rad:N s B) (depth:WordClass.Physical.Num s d)
    (ix:N s i) (v:Words.Out s w val_) :
    Words.Out s w (fun z=>val_ z * ∏ k:Fin 4, entry (d z) k ^ digit (B z) (i z) k) := by
  let p := fun (k:Fin 4) (z:A)=>entry (d z) k ^ digit (B z) (i z) k
  have factor (k:Fin 4) : Words.Out s w (p k) :=
    wordPower s w _ _ wp width.computes (digitFile s B i k bp rad ix) (matrix s w d k width depth)
  have m23 := Words.arithmetic s w _ _ .mul (factor 2) (factor 3)
  have m123 := Words.arithmetic s w _ _ .mul (factor 1) m23
  have m0123 := Words.arithmetic s w _ _ .mul (factor 0) m123
  apply (Words.arithmetic s w _ _ .mul v m0123).congr
  intro z
  simp [Fin.prod_univ_succ,Words.operation,p]

/-- Includes the true transfer matrix, four modular powers per histogram cell,
the fixed-width sum, and the original 2,3,5 padding factors. The packed DFS
file is read by 'coeff'; this function is a real timed fixed-width read, not
an oracle for the count. Every public tally is read from the stated source. -/
theorem post {A:Type} (s:A→Files.Word) (w low B d tw th fi:A→ℕ)
    (v:(z:A)→Fin (B z ^ 4)→ℤ)
    (wp:∀z,2≤w z) (lp:∀z,0<low z) (bp:∀z,0<B z)
    (fit:∀z i,2*(v z i).natAbs<2^low z)
    (width:WordClass.Physical.Num s w) (lwidth:WordClass.Physical.Num s low)
    (rad:WordClass.Physical.Num s B) (depth:WordClass.Physical.Num s d)
    (kFile:WordClass.Physical.Num s tw) (thFile:WordClass.Physical.Num s th)
    (fiFile:WordClass.Physical.Num s fi)
    (coeff:Words.Out (rowSrc s B) (low∘Sigma.fst) (fun z=>v z.1 z.2)) :
    Prints s (fun z=>NativeBinary.encode (w z)
      ((((PermissionUniversalPathRead.padding (th z) (fi z) 0:ℕ):ℤ)*
         (2:ℤ)^(tw z)*weighted (B z) (d z) (v z):ℤ):Word (w z))) := by
  let r := rowSrc s B
  have fst : Prints r (s ∘ Sigma.fst) := (copy r).first
  have widthR := fst.then_ (width.reindex Sigma.fst)
  have wide : Words.Out r (w∘Sigma.fst) (fun z=>v z.1 z.2) :=
    SignedLiteral.resize (low∘Sigma.fst) (w∘Sigma.fst) _ (fun z=>lp z.1) (fun z=>fit z.1 z.2)
      (fst.then_ (lwidth.reindex Sigma.fst)).computes widthR.computes coeff
  have part := oneTerm r (w∘Sigma.fst) (B∘Sigma.fst) (d∘Sigma.fst)
    (fun z=>z.2.val) (fun z=>v z.1 z.2) (fun z=>by change 0 < w z.1; exact (by decide : 0 < 2).trans_le (wp z.1))
    (fun z=>bp z.1) widthR (fst.then_ (rad.reindex Sigma.fst)).computes
    (fst.then_ (depth.reindex Sigma.fst)) (copy r).computes.second wide
  have sum_ : Words.Out s w (fun z=>weighted (B z) (d z) (v z)) := by
    apply (Words.Fold.apply_ s w (fun z=>B z^4)
      (fun z i=>v z i * ∏ k:Fin 4, entry (d z) k ^ digit (B z) i.val k)
      false (fun z=>by have:=wp z; omega) (fun z=>Nat.pow_pos (bp z)) width.computes
      (timesPower 4 rad.computes) part).congr
    intro z; rfl
  have scaleWord : Words.Out s w (fun z=>((PermissionUniversalPathRead.padding (th z) (fi z) 0:ℕ):ℤ)*(2:ℤ)^tw z) := by
    apply (CoefficientWords.isolated_branch s w tw th fi width wp kFile thFile fiFile).computes.congr
    intro z
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
  exact NativeValueOracle.Capped.totalize (Words.arithmetic s w _ _ .mul scaleWord sum_)

#print axioms wordPower
#print axioms matrix
#print axioms digitFile
#print axioms post
end Paper7.DiagonalClockAudit.HistogramPostprocessor
