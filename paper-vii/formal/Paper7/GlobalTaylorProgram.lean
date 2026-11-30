import Paper7.GlobalTaylorMass
import Paper7.RationalChargedModel

/-! A shared rational register program with explicit reciprocal instructions.
Variable division is the composition of a reciprocal and a product. The
public charges read both of the actual rational operands on the zero run. -/
noncomputable section
namespace Paper7.GlobalTaylor
open SharedCircuit
abbrev Wire (I:Type) (n:ℕ):=RationalCharged.Wire I ℚ n
inductive Gate (I:Type) (n:ℕ) where
  | add (a b:Wire I n)
  | sub (a b:Wire I n)
  | mul (a b:Wire I n)
  | inv (a:Wire I n)
variable {I:Type}

def wireJet {n:ℕ} (v:Fin n→Jet I):Wire I n→Jet I
  | .input i=>xJet i
  | .constant c=>cJet c
  | .ref i=>v i

def gateJet {n:ℕ} (cap:ℕ) (v:Fin n→Jet I):Gate I n→Jet I
  | .add a b=>addJet (wireJet v a) (wireJet v b)
  | .sub a b=>subJet (wireJet v a) (wireJet v b)
  | .mul a b=>mulJet cap (wireJet v a) (wireJet v b)
  | .inv a=>invJet cap (wireJet v a)

def jet (cap:ℕ):{n:ℕ}→Program (Gate I) n→Fin n→Jet I
  | _,.empty=>Fin.elim0
  | _,.push p g=>let prev:=jet cap p;Fin.cases (gateJet cap prev g) prev

def value {n:ℕ} (x:I→ℚ) (v:Fin n→ℚ):Gate I n→ℚ
  | .add a b=>a.value x v+b.value x v
  | .sub a b=>a.value x v-b.value x v
  | .mul a b=>a.value x v*b.value x v
  | .inv a=>(a.value x v)⁻¹

def run (x:I→ℚ):{n:ℕ}→Program (Gate I) n→Fin n→ℚ
  | _,.empty=>Fin.elim0
  | _,.push p g=>let prev:=run x p;Fin.cases (value x prev g) prev

def admissible {n:ℕ} (x:I→ℚ) (v:Fin n→ℚ):Gate I n→Prop
  | .inv a=>a.value x v≠0
  | _=>True

def legal (x:I→ℚ):{n:ℕ}→Program (Gate I) n→Prop
  | _,.empty=>True
  | _,.push p g=>legal x p ∧ admissible x (run x p) g

theorem wire_origin {n:ℕ} (v:Fin n→Jet I) (a:Wire I n): (wireJet v a).origin=a.value 0 (fun i=>(v i).origin):=by cases a <;>rfl

theorem origins (cap:ℕ) {n:ℕ} (p:Program (Gate I) n): (fun i=>(jet cap p i).origin)=run 0 p:=by
  induction p with
  | empty=>funext i;exact Fin.elim0 i
  | push p g ih=>
    funext i;refine Fin.cases ?_ (fun j=>congrFun ih j) i
    change (gateJet cap (jet cap p) g).origin=value 0 (run 0 p) g
    cases g <;>simp only [gateJet,value,addJet,subJet,mulJet,invJet,wire_origin,ih]

def D {n:ℕ} (v:Fin n→ℚ):Gate I n→ℕ
  | .add ..|.sub ..=>1
  | .mul a b=>(a.value 0 v).den*(b.value 0 v).den
  | .inv a=>((a.value 0 v)⁻¹).den^2

def L {n:ℕ} (v:Fin n→ℚ):Gate I n→ℚ
  | .add ..|.sub ..=>2
  | .mul a b=>mulL (a.value 0 v) (b.value 0 v)
  | .inv a=>invL (a.value 0 v)⁻¹

def Q:{n:ℕ}→Program (Gate I) n→ℕ
  | _,.empty=>1
  | _,.push p g=>Q p*D (run 0 p) g

def prodL:{n:ℕ}→Program (Gate I) n→ℚ
  | _,.empty=>1
  | _,.push p g=>prodL p*L (run 0 p) g

def R {n:ℕ} (p:Program (Gate I) n):ℚ:=2*prodL p

theorem step_pos {n:ℕ} (v:Fin n→ℚ) (g:Gate I n):0<D v g ∧ 1≤L v g:=by
  cases g with
  | add a b|sub a b=>norm_num [D,L]
  | mul a b=>exact ⟨Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _),mulL_one ..⟩
  | inv a=>exact ⟨Nat.pow_pos (Rat.den_pos _),invL_one ..⟩

theorem products {n:ℕ} (p:Program (Gate I) n):0<Q p ∧ 1≤prodL p:=by
  induction p with
  | empty=>exact ⟨Nat.zero_lt_one,le_rfl⟩
  | push p g ih=>have h:=step_pos (run 0 p) g;exact ⟨Nat.mul_pos ih.1 h.1,one_le_mul_of_one_le_of_one_le ih.2 h.2⟩

structure Good (q:ℕ) (ρ z:ℚ) (a:Jet I):Prop where
  clean:Clean q a.tail
  order_:Order 1 a.tail
  mass_:mass ρ a.tail≤z

theorem wire_good {n q:ℕ} {ρ z:ℚ} (v:Fin n→Jet I) (old:∀i,Good q ρ z (v i)) (positive:0≤ρ) (bound:ρ≤z) (w:Wire I n):
    Good q ρ z (wireJet v w):=by
  cases w with
  | input i=>
    refine ⟨?_,?_,?_⟩
    · intro a ha;obtain rfl:=List.mem_singleton.mp ha;simp
    · intro a ha;obtain rfl:=List.mem_singleton.mp ha;exact le_rfl
    · simpa [wireJet,xJet,mass,total,weight] using bound
  | constant c=>exact ⟨by simp [wireJet,cJet,Clean],by simp [wireJet,cJet,Order],positive.trans bound⟩
  | ref i=>exact old i

theorem step_good {n q:ℕ} {ρ z:ℚ} (cap:ℕ) (v:Fin n→Jet I) (values:Fin n→ℚ) (origin:(fun i=>(v i).origin)=values)
    (old:∀i,Good q ρ z (v i)) (positive:0≤ρ) (bound:ρ≤z) (g:Gate I n) (small:2*L values g*z≤1):
    Good (q*D values g) ρ (L values g*z) (gateJet cap v g):=by
  have o (w:Wire I n):(wireJet v w).origin=w.value 0 values:=by rw [wire_origin,origin]
  have g0:=wire_good v old positive bound
  have z0:=positive.trans bound
  have sz:z≤1:=by have h:=mul_le_mul_of_nonneg_right (step_pos values g).2 z0;nlinarith only [h,small,z0]
  cases g with
  | add a b=>simp only [D,Nat.mul_one,L];exact ⟨clean_add (g0 a).clean (g0 b).clean,order_add (g0 a).order_ (g0 b).order_,add_mass _ _ (g0 a).mass_ (g0 b).mass_⟩
  | sub a b=>simp only [D,Nat.mul_one,L];exact ⟨clean_add (g0 a).clean (clean_neg (g0 b).clean),order_add (g0 a).order_ (order_scale _ (g0 b).order_),sub_mass _ _ (g0 a).mass_ (g0 b).mass_⟩
  | mul a b=>
    simp only [D,L,←o]
    refine ⟨mul_clear cap q _ _ (g0 a).clean (g0 b).clean (g0 a).order_ (g0 b).order_,?_,mul_mass positive cap _ _ (g0 a).mass_ (g0 b).mass_ sz⟩
    apply order_add (order_add (order_scale _ (g0 b).order_) (order_scale _ (g0 a).order_))
    exact order_trim (fun t ht=>(by decide:1≤1+1).trans (order_times (g0 a).order_ (g0 b).order_ t ht))
  | inv a=>
    simp only [D,L,←o] at small ⊢
    exact ⟨clean_trim (clean_geo _ (g0 a).clean (g0 a).order_ _),order_trim (order_geo _ (g0 a).order_ _),inv_mass positive cap _ (g0 a).mass_ small⟩

theorem registers (cap:ℕ) {n:ℕ} (p:Program (Gate I) n) (ρ:ℚ) (positive:0≤ρ) (fit:2*prodL p*ρ≤1):
    ∀i,Good (Q p) ρ (prodL p*ρ) (jet cap p i):=by
  induction p with
  | empty=>exact fun i=>Fin.elim0 i
  | push p g ih=>
    let l:=L (run 0 p) g
    have big:1≤l:=(step_pos _ g).2
    have pr:=products p
    have bound:ρ≤prodL p*ρ:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right pr.2 positive
    have lifted:prodL p*ρ≤prodL (p.push g)*ρ:=by
      change _≤prodL p*l*ρ;have h:=mul_le_mul_of_nonneg_right big (show 0≤prodL p*ρ from positive.trans bound);nlinarith only [h]
    have old:=ih (by nlinarith only [fit,lifted])
    intro i;refine Fin.cases ?_ (fun j=>?_) i
    · have step:=step_good cap (jet cap p) (run 0 p) (origins ..) old positive bound g (by change _≤1 at fit ⊢;dsimp [prodL] at fit;nlinarith only [fit])
      simpa only [Q,prodL,jet,Fin.cases_zero,mul_right_comm,mul_assoc,mul_comm] using step
    · exact ⟨clean_mono (dvd_mul_right ..) (old j).clean,(old j).order_,(old j).mass_.trans lifted⟩

theorem at_radius (cap:ℕ) {n:ℕ} (p:Program (Gate I) n) (i:Fin n):
    Good (Q p) (R p)⁻¹ (1/2) (jet cap p i):=by
  have positive:0<prodL p:=lt_of_lt_of_le (by decide) (products p).2
  have z:prodL p*(R p)⁻¹=1/2:=by unfold R;field_simp
  have h:=registers cap p (R p)⁻¹ (by unfold R;positivity) (by unfold R;rw [mul_inv_cancel₀ (by positivity)]) i
  rwa [z] at h

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.at_radius
