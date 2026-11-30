import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Counting the actual ordered MAIN hash candidates, including repeated
clause indices and all independent coefficient bits. For a fixed assignment
the signed parity sum factors over the P successive choices. -/
namespace Paper7.MainGreedy

abbrev Row (m:ℕ):=List (Fin m×Bool)

def options {m:ℕ} (is:List (Fin m)):=is.flatMap (fun e=>[(e,false),(e,true)])
def rows (m:ℕ):ℕ→List (Row m)
  | 0=>[[]]
  | p+1=>(options (List.finRange m)).flatMap (fun ec=>(rows m p).map (ec::·))

def xor (a b:Bool):Bool:=if a then !b else b
def parity {m:ℕ} (v:Fin m→Bool):Row m→Bool
  | []=>false
  | (e,c)::r=>xor (c && v e) (parity v r)

def mass {α:Type} (ls:List α) (f:α→ℤ):ℤ:=(ls.map f).sum
theorem mass_add {α:Type} (xs ys:List α) (f:α→ℤ):mass (xs++ys) f=mass xs f+mass ys f:=by simp [mass]
theorem mass_flat {α β:Type} (xs:List α) (g:α→List β) (f:β→ℤ):
    mass (xs.flatMap g) f=mass xs (fun x=>mass (g x) f):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>rw [List.flatMap_cons,mass_add,ih];rfl
theorem mass_map {α β:Type} (xs:List α) (g:α→β) (f:β→ℤ):mass (xs.map g) f=mass xs (f∘g):=by simp [mass,List.map_map]
theorem mass_left {α:Type} (xs:List α) (c:ℤ) (f:α→ℤ):(mass xs (fun a=>c*f a))=c*mass xs f:=by
  induction xs with
  | nil=>simp [mass]
  | cons a xs ih=>change _+mass xs _=c*(_+mass xs _);rw [ih,mul_add]
theorem mass_right {α:Type} (xs:List α) (c:ℤ) (f:α→ℤ):(mass xs (fun a=>f a*c))=mass xs f*c:=by
  simpa only [mul_comm _ c] using mass_left xs c f

def signB (a:Bool):ℤ:=if a then -1 else 1
theorem sign_xor (a b:Bool):signB (xor a b)=signB a*signB b:=by cases a <;> cases b <;>decide

def misses {m:ℕ} (v:Fin m→Bool):ℕ:=((List.finRange m).filter (fun e=>!(v e))).length
def hits {m:ℕ} (v:Fin m→Bool):ℕ:=((List.finRange m).filter v).length

theorem split_count {α:Type} (ls:List α) (v:α→Bool):
    (ls.filter v).length+(ls.filter (fun a=>!(v a))).length=ls.length:=by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>cases eq:v a <;> simp [eq] <;>omega

theorem partition {m:ℕ} (v:Fin m→Bool):hits v+misses v=m:=by
  simpa only [hits,misses,List.length_finRange] using split_count (List.finRange m) v

theorem alphabet {m:ℕ} (xs:List (Fin m)) (v:Fin m→Bool):
    mass (options xs) (fun ec=>signB (ec.2 && v ec.1))=2*((xs.filter (fun e=>!(v e))).length:ℤ):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change _+(_+mass (options xs) _)=_
    rw [ih]
    cases eq:v a <;> simp [signB,eq];ring

theorem character {m:ℕ} (v:Fin m→Bool) (P:ℕ):mass (rows m P) (fun r=>signB (parity v r))=(2*(misses v:ℤ))^P:=by
  induction P with
  | zero=>rfl
  | succ p ih=>
    rw [rows,mass_flat]
    have inner (ec:Fin m×Bool):mass ((rows m p).map (ec::·)) (fun r=>signB (parity v r))=
        signB (ec.2 && v ec.1)*(2*(misses v:ℤ))^p:=by
      rw [mass_map]
      change mass (rows m p) (fun r=>signB (xor (ec.2 && v ec.1) (parity v r)))=_
      simp_rw [sign_xor];rw [mass_left,ih]
    simp_rw [inner]
    rw [mass_right,alphabet,pow_succ'];rfl

theorem options_length {m:ℕ} (is:List (Fin m)):(options is).length=2*is.length:=by
  induction is with
  | nil=>rfl
  | cons a is ih=>change (options is).length+1+1=2*(is.length+1);omega

theorem product_length {α β:Type} (xs:List α) (ys:List β) (g:α→β→β):
    (xs.flatMap (fun a=>ys.map (g a))).length=xs.length*ys.length:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_one_mul,Nat.add_comm]

theorem count (m P:ℕ):(rows m P).length=(2*m)^P:=by
  induction P with
  | zero=>rfl
  | succ p ih=>rw [rows,product_length,options_length,List.length_finRange,ih,pow_succ']

theorem row_length {m P:ℕ} {r:Row m} (h:r∈rows m P):r.length=P:=by
  induction P generalizing r with
  | zero=>simp only [rows,List.mem_singleton] at h;subst r;rfl
  | succ p ih=>
    obtain ⟨ec,_,hr⟩:=List.mem_flatMap.mp h
    obtain ⟨xs,hx,rfl⟩:=List.mem_map.mp hr
    simp [ih hx]

theorem favored {α:Type} (ls:List α) (test:α→Bool):
    2*((ls.filter (fun a=>!(test a))).length:ℤ)=(ls.length:ℤ)+mass ls (fun a=>signB (test a)):=by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>cases eq:test a <;> simp [eq,signB,mass] at * <;> omega

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.character
#print axioms Paper7.MainGreedy.count
