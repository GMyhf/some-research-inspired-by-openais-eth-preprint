import Paper7.MainUniformPostfix
import Paper7.MainUniformJetRectangle

/-! Index and legality of each coefficient predecessor. Every token occupies
J adjacent convolution blocks. Operand references always point before its
entire token, even after the earlier coefficient blocks have run. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation
open Postfix Dag

def line (J:ℕ):ℕ:=2*J+1
def stride (J:ℕ):ℕ:=J*line J
def base (J i:ℕ):ℕ:=i*stride J
def anchor (J i k:ℕ):ℕ:=base J i+k*line J
def reg (J i k:ℕ):ℕ:=anchor J i k+2*J

theorem reg_below {J i h k:ℕ} (old:h < i) (col:k<J):reg J h k<base J i:=by
  have within:=Rectangle.behind (n:=J) col (show 2*J<line J from Nat.lt_succ_self _) (base J h)
  have top:base J h+J*line J=base J (h+1):=by simp only [base,stride,Nat.succ_mul]
  exact within.trans_le (top ▸ Nat.mul_le_mul_right (stride J) old)

def Ready (i:ℕ):Token J→Prop
  | .leaf _=>True
  | .op _ r=>0 < r ∧ r < i

def seed (W i:ℕ) (t:Token J) (k:Fin J):Row:=match t with
  | .leaf v=>⟨false,(v k).dag,zero W⟩
  | .op false r=>⟨false,.gate (reg J (i-(r+1)) k.val),.gate (reg J (i-1) k.val)⟩
  | .op true _=>⟨false,zero W,zero W⟩

def factors (W i:ℕ) (t:Token J) (k:Fin J) (z:ℕ):Atom×Atom:=match t with
  | .op true r=>if z≤k.val then (.gate (reg J (i-(r+1)) z),.gate (reg J (i-1) (k.val-z))) else (zero W,zero W)
  | _=>(zero W,zero W)

def col (W i:ℕ) (t:Token J) (k:Fin J):List Row:=Column.rows (seed W i t k) (fun z=>(factors W i t k z).1)
  (fun z=>(factors W i t k z).2) (anchor J i k.val) J

def activeCol (W i:ℕ) (t:Token J) (k:ℕ):List Row:=if h:k<J then col W i t ⟨k,h⟩ else []
def rows (W i:ℕ) (t:Token J):List Row:=Rectangle.list (activeCol W i t) J

theorem col_len (W i:ℕ) (t:Token J) (k:Fin J):(col W i t k).length=line J:=Column.length_rows ..
theorem rows_len (W i:ℕ) (t:Token J):(rows W i t).length=stride J:=Rectangle.length_ _ _ _ (fun k hk=>by rw [activeCol,dif_pos hk,col_len])

theorem older {i r:ℕ} (ok:0<r ∧ r < i):i-(r+1) < i ∧ i-1 < i:=by omega

theorem previous_arg (a:Arg) (off:ℕ):previous off a.dag:=by cases a <;>trivial

theorem before (W i:ℕ) (t:Token J) (ok:Ready i t) (k:Fin J):
    previous (base J i) (seed W i t k).a ∧ previous (base J i) (seed W i t k).b ∧
    ∀z,previous (base J i) (factors W i t k z).1 ∧ previous (base J i) (factors W i t k z).2:=by
  cases t with
  | leaf v=>exact ⟨previous_arg _ _,trivial,fun _=>⟨trivial,trivial⟩⟩
  | op m r=>
    have old:=older ok
    cases m with
    | false=>exact ⟨reg_below old.1 k.isLt,reg_below old.2 k.isLt,fun _=>⟨trivial,trivial⟩⟩
    | true=>
      refine ⟨trivial,trivial,?_⟩;intro z
      by_cases low:z≤k.val
      · simp only [factors,if_pos low];exact ⟨reg_below old.1 (low.trans_lt k.isLt),reg_below old.2 ((Nat.sub_le _ _).trans_lt k.isLt)⟩
      · simp only [factors,if_neg low];exact ⟨trivial,trivial⟩

theorem mono {i k:ℕ} (h:i≤k) {a:Atom} (ok:previous i a):previous k a:=by cases a with|gate _=>exact lt_of_lt_of_le ok h|_=>trivial

def value {A:Type} [CommRing A] [Algebra ℚ A] (W i:ℕ) (t:Token J) (x bank:ℕ→A) (k:Fin J):A:=
  (seed W i t k).value W x bank+∑z∈Finset.range J,((factors W i t k z).1.value W x bank)*((factors W i t k z).2.value W x bank)

theorem value_eq {A:Type} [CommRing A] [Algebra ℚ A] (W i:ℕ) (t:Token J) (ok:Ready i t) (x b c:ℕ→A)
    (same:∀j < base J i,b j=c j) (k:Fin J):value W i t x b k=value W i t x c k:=by
  have prev:=before W i t ok k
  unfold value;congr 1
  · unfold Row.value;rw [previous_value W _ x b c same _ prev.1,previous_value W _ x b c same _ prev.2.1]
  · apply Finset.sum_congr rfl;intro z _
    rw [previous_value W _ x b c same _ (prev.2.2 z).1,previous_value W _ x b c same _ (prev.2.2 z).2]

theorem computed {A:Type} [CommRing A] [Algebra ℚ A] (W i:ℕ) (t:Token J) (ok:Ready i t) (x bank:ℕ→A) (k:Fin J):
    run W x (base J i) (rows W i t) bank (reg J i k.val)=value W i t x bank k:=by
  let vals:=fun j=>if h:j<J then value W i t x bank ⟨j,h⟩ else 0
  have each (j:ℕ) (hj:j<J) (b:ℕ→A) (same:∀h < base J i,b h=bank h):
      run W x (base J i+j*line J) (activeCol W i t j) b (base J i+j*line J+2*J)=vals j:=by
    let v:Fin J:=⟨j,hj⟩;rw [activeCol,dif_pos hj];change run W x (anchor J i j) (col W i t v) b (anchor J i j+2*J)=_
    have within:base J i≤anchor J i j:=Nat.le_add_right ..
    have prev:=before W i t ok v
    have pr:=Column.exact W x b (seed W i t v) (fun z=>(factors W i t v z).1) (fun z=>(factors W i t v z).2) (anchor J i j) J
      (fun z _=>⟨mono within (prev.2.2 z).1,mono within (prev.2.2 z).2⟩)
    simpa only [vals,dif_pos hj] using pr.trans (value_eq W i t ok x b bank same v)
  have r:=Rectangle.values W x bank (base J i) J (line J) (2*J) (activeCol W i t) vals (Nat.lt_succ_self _)
    (fun j hj=>by rw [activeCol,dif_pos hj,col_len]) each k.val k.isLt
  simpa only [vals,dif_pos k.isLt] using r
end Paper7.MainUniform.JetCompilation
#print axioms Paper7.MainUniform.JetCompilation.computed
