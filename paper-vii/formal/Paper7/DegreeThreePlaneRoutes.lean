import Paper7.DegreeThreePlaneGeometry
import Paper7.DegreeThreeExactTable

/-! Integer rectilinear occurrence lines. Each wire takes its own
vertical lane; all starting and finishing horizontal levels are
different, including across the two banks. Crossings are proper and
have unique (vertical, horizontal, side) addresses. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Routes
open scoped Classical
structure Plan (q:ℕ) where
  left:Fin q→ℕ
  right:Fin q→ℕ
  left_inj:Function.Injective left
  right_inj:Function.Injective right

variable {q:ℕ}
def lane (i:Fin q):ℤ:=4*(i.val:ℤ)+2
def wall (q:ℕ):ℤ:=4*(q:ℤ)+4
def level (p:Plan q) (h:Fin q×Bool):ℤ:=if h.2 then 4*(p.right h.1:ℤ)+2 else 4*(p.left h.1:ℤ)
theorem lane_inj:Function.Injective (@lane q):=by
  intro i j h;unfold lane at h;apply Fin.ext;omega
theorem lane_room (i:Fin q):0<lane i ∧ lane i<wall q:=by unfold lane wall;have:=i.isLt;omega

theorem level_inj (p:Plan q):Function.Injective (level p):=by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  cases a <;>cases b
  · change 4*(p.left i:ℤ)=4*(p.left j:ℤ) at eq
    have u:p.left i=p.left j:=by omega
    exact Prod.ext (p.left_inj u) rfl
  · change 4*(p.left i:ℤ)=4*(p.right j:ℤ)+2 at eq
    omega
  · change 4*(p.right i:ℤ)+2=4*(p.left j:ℤ) at eq
    omega
  · change 4*(p.right i:ℤ)+2=4*(p.right j:ℤ)+2 at eq
    have u:p.right i=p.right j:=by omega
    exact Prod.ext (p.right_inj u) rfl

def hstart (p:Plan q) (h:Fin q×Bool):Point:=(if h.2 then lane h.1 else 0,level p h)
def hstop (p:Plan q) (h:Fin q×Bool):Point:=(if h.2 then wall q else lane h.1,level p h)
def vstart (p:Plan q) (i:Fin q):Point:=(lane i,level p (i,false))
def vstop (p:Plan q) (i:Fin q):Point:=(lane i,level p (i,true))

theorem horizontal (p:Plan q) (h:Fin q×Bool) (z:RealPoint) (on_:On (hstart p h) (hstop p h) z):
    z.2=(level p h:ℝ):=by
  obtain ⟨t,_,_,_,eq⟩:=on_;change z.2=(1-t)*(level p h:ℝ)+t*level p h at eq;rw [eq];ring
theorem vertical (p:Plan q) (i:Fin q) (z:RealPoint) (on_:On (vstart p i) (vstop p i) z):
    z.1=(lane i:ℝ):=by
  obtain ⟨t,_,_,eq,_⟩:=on_;change z.1=(1-t)*(lane i:ℝ)+t*lane i at eq;rw [eq];ring

def center (p:Plan q) (a:Fin q×(Fin q×Bool)):Point:=(lane a.1,level p a.2)
theorem center_inj (p:Plan q):Function.Injective (center p):=by
  intro u v e;exact Prod.ext (lane_inj (congrArg Prod.fst e)) (level_inj p (congrArg Prod.snd e))
def crossing (p:Plan q) (a:Fin q×(Fin q×Bool)):Prop:=
  a.1≠a.2.1 ∧ (hstart p a.2).1<lane a.1 ∧ lane a.1<(hstop p a.2).1 ∧
    min (level p (a.1,false)) (level p (a.1,true))<level p a.2 ∧
    level p a.2<max (level p (a.1,false)) (level p (a.1,true))
instance (p:Plan q) (a:Fin q×(Fin q×Bool)):Decidable (crossing p a):=by unfold crossing;infer_instance

theorem same_band (p:Plan q) (z:RealPoint) (h k:Fin q×Bool)
    (a:On (hstart p h) (hstop p h) z) (b:On (hstart p k) (hstop p k) z):h=k:=by
  apply level_inj p;exact_mod_cast (horizontal p h z a).symm.trans (horizontal p k z b)
theorem same_lane (p:Plan q) (z:RealPoint) (i j:Fin q)
    (a:On (vstart p i) (vstop p i) z) (b:On (vstart p j) (vstop p j) z):i=j:=by
  apply lane_inj;exact_mod_cast (vertical p i z a).symm.trans (vertical p j z b)

theorem actual (p:Plan q) (i:Fin q) (h:Fin q×Bool) (different:i≠h.1) (z:RealPoint)
    (v:On (vstart p i) (vstop p i) z) (b:On (hstart p h) (hstop p h) z):
    z=real (center p (i,h)) ∧ crossing p (i,h):=by
  have coord:z=real (center p (i,h)):=Prod.ext (vertical p i z v) (horizontal p h z b)
  refine ⟨coord,different,?_⟩
  rw [coord] at v b;have hb:=on_integer b;have vb:=on_integer v
  have neq:lane i≠lane h.1:=fun eq=>different (lane_inj eq)
  have ha:level p h≠level p (i,false):=fun e=>different (congrArg Prod.fst (level_inj p e)).symm
  have hc:level p h≠level p (i,true):=fun e=>different (congrArg Prod.fst (level_inj p e)).symm
  have xl:=lane_room i;have yl:=lane_room h.1
  rcases h with ⟨w,f⟩
  have within:min (level p (i,false)) (level p (i,true))≤level p (w,f) ∧
      level p (w,f)≤max (level p (i,false)) (level p (i,true)):=⟨vb.2.2.1,vb.2.2.2⟩
  have between:min (level p (i,false)) (level p (i,true))<level p (w,f) ∧
      level p (w,f)<max (level p (i,false)) (level p (i,true)):=by
    rcases le_total (level p (i,false)) (level p (i,true)) with e|e
    · simp only [min_eq_left e,max_eq_right e] at within ⊢;omega
    · simp only [min_eq_right e,max_eq_left e] at within ⊢;omega
  cases f
  · have size:lane i≤lane w:=by
      have m:=hb.2.1;change lane i≤max 0 (lane w) at m;simpa only [max_eq_right yl.1.le] using m
    exact ⟨xl.1,lt_of_le_of_ne size neq,between⟩
  · have size:lane w≤lane i:=by
      have m:=hb.1;change min (lane w) (wall q)≤lane i at m;simpa only [min_eq_left yl.2.le] using m
    exact ⟨lt_of_le_of_ne size (Ne.symm neq),xl.2,between⟩

def occurrences {n m:ℕ} (T:ExactTable n m):Plan (m*3) where
  left j:=(m*3)*(T.owner (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val+j.val
  right:=Fin.val
  left_inj:=by
    intro i j eq
    have same:=congrArg (fun x=>x%(m*3)) eq
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at same
    exact Fin.ext same
  right_inj:=Fin.val_injective

def all (p:Plan q):Finset (Fin q×(Fin q×Bool)):=Finset.univ.filter (crossing p)
theorem bound (p:Plan q):(all p).card≤2*q^2:=by
  have h:=Finset.card_le_univ (all p)
  simpa [Fintype.card_prod,pow_two,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Routes
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Routes.actual
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Routes.bound
