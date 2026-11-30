import Paper7.AlgebraPermissionAtomicRowCode

/-! A concrete, width-indexed instruction tree compiled from the supplied
sparse coefficient list. The estimates count its actual arithmetic nodes,
its low tests and both constant branches. -/
namespace Paper7.AtomicTableCode
open Finset FinitePrecision AtomicProgram AtomicHistory AtomicSpan AtomicCode AtomicRowCode AtomicRowValues AtomicNecessity
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ} {L:List ℕ} {p:ℕ}
abbrev Row (w:I→ℕ) (p:ℕ):=List (Bit w)×Word p
def admissible (A c:ℕ) (r:Row w p):Prop:=r.1.Nodup ∧ 2^min p (mu A c r.1.toFinset)∣r.2.val
def entry (r:Row w p) (x:Cube w):ℕ:=if r.1.toFinset⊆x then r.2.val else 0

def row (r:Row w p) (c:ℕ) (L:List ℕ) (hp:0<p):Code w c L p:=
  if mu L.sum c r.1.toFinset<p then
    .bin .mul (marked r.1 c L p hp) (.lit L p hp (r.2.val/scale_ L.sum c r.1))
  else .lit L p hp 0

theorem row_trace (r:Row w p) (c:ℕ) (L:List ℕ) (hp:0<p) (W:ℕ)
    (legal:admissible L.sum c r) (bound:∀b∈r.1,w b.1≤W):
    Works (row r c L hp) (entry r) (3*budget r.1 L+9) (p+W):=by
  by_cases small:mu L.sum c r.1.toFinset<p
  · rw [row,if_pos small]
    have gate:=marked_trace r.1 legal.1 c L p W hp small bound
    have divisible:scale_ L.sum c r.1∣r.2.val:=by simpa only [scale_,min_eq_right small.le] using legal.2
    refine ⟨⟨gate.safe,trivial⟩,?_,?_,?_⟩
    · intro x
      change (marked r.1 c L p hp).eval x*(r.2.val/scale_ L.sum c r.1:ℕ)=_
      rw [gate.value,←Nat.cast_mul]
      by_cases selected:r.1.toFinset⊆x
      · simp [entry,flag,selected,Nat.mul_div_cancel' divisible]
      · simp [entry,flag,selected]
    · change (marked r.1 c L p hp).nodes+1+1≤_;have prize:=gate.nodes;omega
    · change max p (max (marked r.1 c L p hp).peak p)≤_;have upper:=gate.peak;omega
  · rw [row,if_neg small]
    have divisible:2^p∣r.2.val:=by simpa only [min_eq_left (Nat.le_of_not_gt small)] using legal.2
    have vanish:r.2.val=0:=by
      by_contra ne
      exact (ZMod.val_lt r.2).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) divisible)
    refine ⟨trivial,?_,?_,?_⟩
    · intro x;simp [Code.eval,entry,vanish]
    · change 1≤_;omega
    · change p≤_;omega

def program (c:ℕ) (L:List ℕ) (hp:0<p):List (Row w p)→Code w c L p
  | []=>.lit L p hp 0
  | r::rs=>.bin .add (row r c L hp) (program c L hp rs)

def positions (l:List (Row w p)):ℕ:=(l.map (fun r=>r.1.length)).sum
def output (l:List (Row w p)) (x:Cube w):ℕ:=(l.map (fun r=>entry r x)).sum

theorem program_trace (l:List (Row w p)) (c:ℕ) (L:List ℕ) (hp:0<p) (W:ℕ)
    (legal:∀r∈l,admissible L.sum c r) (bound:∀r∈l,∀b∈r.1,w b.1≤W):
    Works (program c L hp l) (output l) (3*positions l*(L.length+12)+13*l.length+1) (p+W):=by
  induction l with
  | nil=>constructor <;> simp [program,output,positions,Code.safe,Code.nodes,Code.peak,Code.eval]
  | cons r l ih=>
    have h:=row_trace r c L hp W (legal r (by simp)) (bound r (by simp))
    have tail:=ih (fun v hv=>legal v (by simp [hv])) (fun v hv=>bound v (by simp [hv]))
    refine ⟨⟨h.safe,tail.safe⟩,?_,?_,?_⟩
    · intro x;change (row r c L hp).eval x+(program c L hp l).eval x=(entry r x+output l x:ℕ)
      rw [h.value,tail.value,Nat.cast_add]
    · change (row r c L hp).nodes+(program c L hp l).nodes+1≤3*(r.1.length+positions l)*(L.length+12)+13*(l.length+1)+1
      have n:=h.nodes;have m:=tail.nodes;dsimp only [budget] at n
      nlinarith only [n,m]
    · change max p (max (row r c L hp).peak (program c L hp l).peak)≤_
      have a:=h.peak;have b:=tail.peak;omega

theorem original (l:List (Row w p)) (c:ℕ) (L:List ℕ) (hp:0<p) (W:ℕ)
    (legal:∀r∈l,admissible L.sum c r) (bound:∀r∈l,∀b∈r.1,w b.1≤W):
    let q:=program c L hp l
    q.safe ∧ (∀x,q.eval x=AtomicNormal.table (l.map (fun r=>(r.1.toFinset,r.2))) x) ∧
    q.nodes≤3*positions l*(L.length+12)+13*l.length+1 ∧ q.peak≤p+W:=by
  dsimp only
  have res:=program_trace l c L hp W legal bound
  refine ⟨res.safe,?_,res.nodes,res.peak⟩
  intro x;rw [res.value]
  clear res legal bound
  induction l with
  | nil=>simp [output,AtomicNormal.table]
  | cons r l ih=>
    change ((entry r x+output l x:ℕ):Word p)=(if r.1.toFinset⊆x then r.2 else 0)+AtomicNormal.table (l.map (fun r=>(r.1.toFinset,r.2))) x
    rw [Nat.cast_add,ih]
    by_cases sel:r.1.toFinset⊆x <;> simp [entry,sel]

#print axioms original
end Paper7.AtomicTableCode
