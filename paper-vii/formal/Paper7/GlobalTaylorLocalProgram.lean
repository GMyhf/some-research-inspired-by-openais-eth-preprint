import Paper7.GlobalTaylorLocalPair
import Paper7.GlobalTaylorNilpotent

/-! Interpret the very same register program in a commutative rational
algebra. Its actual recurrence is unchanged. Unit inverses are recorded by
their product equation, which also applies in truncated Taylor algebras. -/
noncomputable section
namespace Paper7.GlobalTaylor.Local
open SharedCircuit Polynomial
variable {I S:Type} [CommRing S] [Algebra ℚ S]

def input (dir:I→ℤ) (q:ℕ) (t:S):I→S:=fun i=>(q:S)*t*(dir i:S)
def wireP {n:ℕ} (dir:I→ℤ) (q:ℕ) (P:Fin n→Pair):Wire I n→Pair
  | .input i=>⟨C ((q:ℤ)*dir i),0⟩
  | .constant _=>⟨0,0⟩
  | .ref i=>P i

def gateP {n:ℕ} (dir:I→ℤ) (q:ℕ) (v:Fin n→ℚ) (P:Fin n→Pair):Gate I n→Pair
  | .add a b=>plus false (wireP dir q P a) (wireP dir q P b)
  | .sub a b=>plus true (wireP dir q P a) (wireP dir q P b)
  | .mul a b=>product (a.value 0 v) (b.value 0 v) (wireP dir q P a) (wireP dir q P b)
  | .inv a=>recip (a.value 0 v)⁻¹ (wireP dir q P a)

def model (dir:I→ℤ):{n:ℕ}→Program (Gate I) n→Fin n→Pair
  | _,.empty=>Fin.elim0
  | _,.push p g=>let prev:=model dir p
                 Fin.cases (gateP dir (Q p) (run 0 p) prev g) (fun i=>shift (D (run 0 p) g) (prev i))

def read {n:ℕ} (x:I→S) (v:Fin n→S):Wire I n→S
  | .input i=>x i
  | .constant c=>algebraMap ℚ S c
  | .ref i=>v i

def Step {n:ℕ} (x:I→S) (v:Fin n→S) (g:Gate I n) (next:S):Prop:=
  match g with
  | .add a b=>next=read x v a+read x v b
  | .sub a b=>next=read x v a-read x v b
  | .mul a b=>next=read x v a*read x v b
  | .inv a=>read x v a*next=1

inductive Exec (x:I→S):{n:ℕ}→(p:Program (Gate I) n)→(Fin n→S)→Prop
  | empty:Exec x .empty Fin.elim0
  | push {n:ℕ} {p:Program (Gate I) n} {v:Fin n→S} (valid:Exec x p v) (g:Gate I n) (y:S) (law:Step x v g y):
      Exec x (p.push g) (Fin.cases y v)

theorem wire_fits {n:ℕ} (dir:I→ℤ) (q:ℕ) (t:S) (c:Fin n→ℚ) (P:Fin n→Pair) (z:Fin n→S)
    (old:∀i,Fits t (c i) (P i) (z i)) (w:Wire I n):
    Fits t (w.value 0 c) (wireP dir q P w) (read (input dir q t) z w):=by
  cases w with
  | ref i=>exact old i
  | input i=>simp [Fits,read,input,wireP,RationalCharged.Wire.value,bot];ring
  | constant c=>simp [Fits,read,wireP,RationalCharged.Wire.value,bot]

theorem fits_run {n:ℕ} (dir:I→ℤ) (p:Program (Gate I) n) (orig:legal 0 p) (t:S) (z:Fin n→S)
    (exec:Exec (input dir (Q p) t) p z):∀i,Fits t (run 0 p i) (model dir p i) (z i):=by
  induction p generalizing t with
  | empty=>exact fun i=>Fin.elim0 i
  | push p g ih=>
    cases exec with | push old _ y law=>
      let c:=run 0 p;let d:=D c g
      have ex:input dir (Q (p.push g)) t=input dir (Q p) ((d:S)*t):=by funext i;simp only [input,Q,Nat.cast_mul,d,c];ring
      rw [ex] at old law
      have done_:=ih orig.1 ((d:S)*t) _ old
      have W:=wire_fits dir (Q p) ((d:S)*t) c (model dir p) _ done_
      intro i;refine Fin.cases ?_ (fun j=>fit_shift t _ d _ _ (done_ j)) i
      change Fits t (value 0 c g) (gateP dir (Q p) c (model dir p) g) y
      cases g with
      | add a b=>simp only [d,D,Nat.cast_one,one_mul] at W law;rw [show y=_ from law];exact fit_plus t _ _ _ _ _ _ false (W a) (W b)
      | sub a b=>simp only [d,D,Nat.cast_one,one_mul] at W law;rw [show y=_ from law];exact fit_plus t _ _ _ _ _ _ true (W a) (W b)
      | mul a b=>rw [show y=_ from law];exact fit_product t _ _ _ _ _ _ (W a) (W b)
      | inv a=>exact fit_recip t _ _ _ y orig.2 law (W a)

theorem read_jet {n:ℕ} (x:I→S) (v:Fin n→Jet I) (w:Wire I n):jetValue x (wireJet v w)=read x (fun i=>jetValue x (v i)) w:=by
  cases w with
  | ref i=>rfl
  | input i=>simp [wireJet,xJet,jetValue,sumValue,total,wordValue,read]
  | constant c=>simp [wireJet,cJet,jetValue,sumValue,total,read]

theorem jet_exec {n cap:ℕ} (p:Program (Gate I) n) (orig:legal 0 p) (x:I→S) (nil_:Vanishes cap x):
    Exec x p (fun i=>jetValue x (jet cap p i)):=by
  induction p with
  | empty=>
    have e:(fun i:Fin 0=>jetValue x (jet cap (.empty:Program (Gate I) 0) i))=Fin.elim0:=funext fun i=>Fin.elim0 i
    rw [e];exact Exec.empty
  | push p g ih=>
    have exact_ (w:Wire I _):(wireJet (jet cap p) w).origin=w.value 0 (run 0 p):=by rw [wire_origin,origins]
    have positive (w:Wire I _):Order 1 (wireJet (jet cap p) w).tail:=by
      cases w with
      | ref i=>exact (at_radius cap p i).order_
      | input i=>intro a ha;obtain rfl:=List.mem_singleton.mp ha;exact le_rfl
      | constant c=>simp [wireJet,cJet,Order]
    have eq_:(fun i=>jetValue x (jet cap (p.push g) i))=
        Fin.cases (jetValue x (gateJet cap (jet cap p) g)) (fun i=>jetValue x (jet cap p i)):=by
      funext i;refine Fin.cases rfl (fun _=>rfl) i
    rw [eq_];apply Exec.push (ih orig.1)
    cases g with
    | add a b=>simp only [Step,gateJet,←read_jet];simp only [jetValue,addJet,map_add,value_add];ring
    | sub a b=>simp only [Step,gateJet,←read_jet];simp only [jetValue,subJet,map_sub,value_add,value_scale,map_neg,map_one];ring
    | mul a b=>simp only [Step,gateJet,jet_mul x nil_,read_jet]
    | inv a=>simp only [Step,gateJet,←read_jet];apply jet_inv x nil_ _ _ (positive a);rw [exact_];exact orig.2

end Paper7.GlobalTaylor.Local
#print axioms Paper7.GlobalTaylor.Local.fits_run
#print axioms Paper7.GlobalTaylor.Local.jet_exec
