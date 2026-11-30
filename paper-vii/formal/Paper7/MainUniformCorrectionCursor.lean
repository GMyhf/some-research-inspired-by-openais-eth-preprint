import Paper7.MainUniformCorrectionWords
import Paper7.MainUniformBinaryOrder
import Paper7.MainUniformTaylorMismatch

/-! A rank cursor consumes one declared position and appends its two
actual mask bits. Its residual rank stays inside the corresponding
binomial prefix interval, so the same O(n)-bit register width suffices
for every comparison. -/
noncomputable section
namespace Paper7.MainUniform.Corrections
open NativeDfsControl NativeDfsControl.Files NativeBinary Numbers

def bits:Symbol→Word|none=>[false,false]|some b=>[true,b]
def packed (a:List Symbol):Word:=a.flatMap bits
theorem length_packed (a:List Symbol):(packed a).length=2*a.length:=by
  have size (h:Symbol):(bits h).length=2:=by cases h <;>rfl
  induction a with
  | nil=>rfl
  | cons h xs ih=>change (bits h++packed xs).length=_;rw [List.length_append,size,ih,List.length_cons];omega

structure Query where
  n : ℕ
  q : ℕ
  r : ℕ
  rows : 0<n
  live : r<total n q
def Query.w (p:Query):ℕ:=2*p.n+4
def Query.file (p:Query):Word:=pair (tally p.n) (pair (tally p.q) (encode p.w (p.r:FinitePrecision.Word p.w)))
structure Cursor where
  left : ℕ
  q : ℕ
  r : ℕ
  prefix_ : List Symbol
def Cursor.next (c:Cursor):Cursor:=
  let h:=c.left-1
  ⟨h,rest h c.q c.r,residual h c.q c.r,c.prefix_++[tag h c.q c.r]⟩
def Query.state (p:Query):ℕ→Cursor
  | 0=>⟨p.n,p.q,p.r,[]⟩
  | j+1=>(p.state j).next
theorem Query.left_ (p:Query) (j:ℕ):(p.state j).left=p.n-j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>change (p.state j).left-1=p.n-(j+1);rw [ih];omega

theorem Query.invariant (p:Query) (j:ℕ) (inside:j≤p.n):
    let c:=p.state j
    c.r<total c.left c.q ∧ c.q≤p.q ∧ c.prefix_.length=j ∧ c.prefix_++word c.left c.q c.r=word p.n p.q p.r:=by
  induction j with
  | zero=>exact ⟨p.live,le_rfl,rfl,rfl⟩
  | succ j ih=>
    let c:=p.state j;let h:=c.left-1
    obtain ⟨small,budget,length_,eq_⟩:=ih (by omega)
    have left:c.left=h+1:=by change (p.state j).left=(p.state j).left-1+1;rw [p.left_];omega
    change c.r<total c.left c.q at small
    rw [left] at small
    have next:=lower h c.q c.r small
    have quota:rest h c.q c.r≤c.q:=by unfold rest;split <;>omega
    refine ⟨next,quota.trans budget,?_,?_⟩
    · change c.prefix_.length=j at length_
      change (c.prefix_++[_]).length=j+1;simp only [List.length_append,List.length_singleton,length_]
    · change (c.prefix_++[tag h c.q c.r])++word h (rest h c.q c.r) (residual h c.q c.r)=_
      change c.prefix_++word c.left c.q c.r=_ at eq_
      rw [left,word] at eq_;simpa only [List.append_assoc,List.singleton_append] using eq_

theorem Query.final_ (p:Query):(p.state p.n).prefix_=word p.n p.q p.r:=by
  have eq_:=(p.invariant p.n le_rfl).2.2.2
  rw [p.left_,Nat.sub_self,word,List.append_nil] at eq_;exact eq_

theorem space (n h q:ℕ) (le_:h≤n):total h q<2^(2*n+4):=by
  have u:3^h≤4^n:=(Nat.pow_le_pow_left (by decide) h).trans (Nat.pow_le_pow_right (by decide) le_)
  have v:4^n=2^(2*n):=by rw [pow_mul];rfl
  rw [v] at u
  have pos:=Nat.two_pow_pos (2*n)
  rw [pow_add];norm_num
  have small:total h q≤2^(2*n):=(bounded h q).trans u
  omega

def Query.frame (p:Query) (j:ℕ):Word:=
  let c:=p.state j
  pair p.file (pair (tally c.left) (pair (tally c.q) (pair (encode p.w (c.r:FinitePrecision.Word p.w)) (packed c.prefix_))))
abbrev Live:=Σp:Query,Fin p.n
def src (z:Live):Word:=z.1.frame z.2.val
def cur (z:Live):Cursor:=z.1.state z.2.val
def w (z:Live):ℕ:=z.1.w
def remLen (z:Live):ℕ:=(cur z).left-1
def allowance (z:Live):ℕ:=(cur z).q
def index (z:Live):ℕ:=(cur z).r
def absent (z:Live):ℕ:=total (remLen z) (allowance z)
def cutoff (z:Live):ℕ:=absent z+block (remLen z) (allowance z)

theorem less_left (z:Live):(cur z).left=remLen z+1:=by
  change (z.1.state z.2.val).left=(z.1.state z.2.val).left-1+1
  rw [z.1.left_];have:=z.2.isLt;omega
theorem cap (z:Live):total (cur z).left (allowance z)<2^w z:=by
  apply space;rw [cur,z.1.left_];omega
theorem ranked (z:Live):index z<total (cur z).left (allowance z):=(z.1.invariant z.2.val z.2.isLt.le).1
theorem ranked_cap (z:Live):index z<2^w z:=(ranked z).trans (cap z)
theorem cut_cap (z:Live):cutoff z<2^w z:=by
  have limit:=cap z;rw [less_left,intervals] at limit
  change total (remLen z) (allowance z)+block (remLen z) (allowance z)<_;omega
theorem absent_cap (z:Live):absent z<2^w z:=(Nat.le_add_right _ _).trans_lt (cut_cap z)
theorem workspace (p:Query) (j:ℕ) (inside:j≤p.n):(p.frame j).length≤16*(p.file.length+1)^1:=by
  obtain ⟨_,b,l,_⟩:=p.invariant j inside
  have original:p.file.length=2*p.n+2*p.q+p.w+2:=by simp only [Query.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,encode_length];omega
  simp only [Query.frame,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,encode_length,length_packed,p.left_,l,pow_one]
  omega

end Paper7.MainUniform.Corrections
#print axioms Paper7.MainUniform.Corrections.Query.invariant
#print axioms Paper7.MainUniform.Corrections.workspace
