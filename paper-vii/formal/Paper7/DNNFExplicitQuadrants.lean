import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Half-open quadrants of the nonzero integer lattice. Two outward
shears have disjoint images even on the included coordinate axis. -/
namespace Paper7.DNNF.Explicit

abbrev Point := ℤ×ℤ
def Quarter := {z : Point // 0<z.1 ∧ 0≤z.2}
abbrev Arena := Fin 4×Quarter

def rotate (j : Fin 4) (z : Point) : Point := match j.val with
  | 0=>z
  | 1=>(-z.2,z.1)
  | 2=>(-z.1,-z.2)
  | _=>(z.2,-z.1)

def unrotate (j : Fin 4) (z : Point) : Point := match j.val with
  | 0=>z
  | 1=>(z.2,-z.1)
  | 2=>(-z.1,-z.2)
  | _=>(-z.2,z.1)

theorem unrotate_rotate (j : Fin 4) (z : Point) : unrotate j (rotate j z)=z := by
  fin_cases j <;> simp [rotate,unrotate]

theorem rotate_unrotate (j : Fin 4) (z : Point) : rotate j (unrotate j z)=z := by
  fin_cases j <;> simp [rotate,unrotate]

def place (a : Arena) : Point := rotate a.1 a.2.val

def sector (z : Point) : Fin 4 :=
  if 0<z.1 ∧ 0≤z.2 then 0 else
  if z.1≤0 ∧ 0<z.2 then 1 else
  if z.1<0 ∧ z.2≤0 then 2 else 3

theorem sector_place (a : Arena) : sector (place a)=a.1 := by
  rcases a with ⟨j,⟨⟨x,y⟩,hx,hy⟩⟩
  fin_cases j <;> simp only [place,rotate,sector]
  all_goals split_ifs <;> simp_all <;> omega

theorem place_injective : Function.Injective place := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have ij: i=j:=by simpa only [sector_place] using congrArg sector eq
  subst j
  apply Prod.ext
  · rfl
  apply Subtype.ext
  have h:=congrArg (unrotate i) eq
  simpa only [place,unrotate_rotate] using h

theorem place_nonzero (a : Arena) : place a≠(0,0) := by
  intro h
  have v:=congrArg (unrotate a.1) h
  have zero (j : Fin 4) : unrotate j (0,0)=(0,0):=by fin_cases j <;> rfl
  rw [place,unrotate_rotate,zero] at v
  have first:=congrArg Prod.fst v
  have positive:=a.2.property.1
  omega

theorem place_surjective (z : Point) (nonzero : z≠(0,0)) : ∃a : Arena,place a=z := by
  rcases z with ⟨x,y⟩
  by_cases first:0<x ∧ 0≤y
  · exact ⟨⟨0,⟨(x,y),first⟩⟩,rfl⟩
  by_cases second:x≤0 ∧ 0<y
  · refine ⟨⟨1,⟨(y,-x),by constructor <;> omega⟩⟩,?_⟩
    simp [place,rotate]
  by_cases third:x<0 ∧ y≤0
  · refine ⟨⟨2,⟨(-x,-y),by constructor <;> omega⟩⟩,?_⟩
    simp [place,rotate]
  have fourth:0≤x ∧ y<0:=by
    have nz : ¬(x=0 ∧ y=0) := fun h=>nonzero (by rcases h with ⟨rfl,rfl⟩;rfl)
    omega
  refine ⟨⟨3,⟨(-y,x),by constructor <;> omega⟩⟩,?_⟩
  simp [place,rotate]

def left (a : Quarter) : Quarter := ⟨(a.val.1,a.val.1+a.val.2),by
  have h:=a.property;constructor <;> omega⟩

def right (a : Quarter) : Quarter := ⟨(a.val.1+a.val.2,a.val.2),by
  have h:=a.property;constructor <;> omega⟩

def child (a : Arena) (b : Bool) : Arena := (a.1,if b then right a.2 else left a.2)

theorem child_injective : Function.Injective (fun p : Arena×Bool=>child p.1 p.2) := by
  rintro ⟨⟨i,a⟩,b⟩ ⟨⟨j,c⟩,d⟩ eq
  have ij:i=j:=congrArg Prod.fst eq
  subst j
  have vals:=congrArg (fun p : Arena=>p.2.val) eq
  have hx:=congrArg Prod.fst vals
  have hy:=congrArg Prod.snd vals
  have ha:=a.property
  have hc:=c.property
  cases b <;> cases d <;> simp only [child,left,right,Bool.false_eq_true,if_false,if_true] at hx hy
  · have ac:a=c:=by
      apply Subtype.ext
      apply Prod.ext <;> omega
    subst c
    rfl
  · omega
  · omega
  · have ac:a=c:=by
      apply Subtype.ext
      apply Prod.ext <;> omega
    subst c
    rfl

def shear (b : Bool) (z : Point) : Point := if b then (z.1+z.2,z.2) else (z.1,z.1+z.2)

def outward (j : Fin 4) (b : Bool) (z : Point) := rotate j (shear b (unrotate j z))

theorem child_position (a : Arena) (b : Bool) : place (child a b)=outward a.1 b (place a) := by
  simp only [outward,place,unrotate_rotate]
  cases b <;> rfl

theorem shear_inverse (b : Bool) (z : Point) :
    (if b then ((shear b z).1-(shear b z).2,(shear b z).2)
      else ((shear b z).1,(shear b z).2-(shear b z).1))=z := by
  cases b <;> simp [shear]

#print axioms place_injective
#print axioms place_surjective
#print axioms child_injective
#print axioms child_position
end Paper7.DNNF.Explicit
