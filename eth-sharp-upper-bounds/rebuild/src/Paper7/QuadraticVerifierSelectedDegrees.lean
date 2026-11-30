import Paper7.QuadraticVerifierSelectedCount

/-! A decidable, syntactic certificate for the quadratic cut promise.
An uncut nonlinear signal may pass through arbitrary affine gates,
but it must not enter a further nonlinear gate. -/

namespace Paper7.QuadraticVerifier.SelectedDegrees
open SharedCircuit TruthCNF Selected GateRows
variable {I : Type} {d n : ℕ}

def AffineRep (f : X d→Bool) := ∃ a : Affine d,∀ x,GateRows.bit (f x)=a.eval x
def QuadRep (f : X d→Bool) := ∃ q : Poly d,∀ x,GateRows.bit (f x)=q.eval x

def lift (a : Affine d) : Poly d := poly a.c a.l (fun _ _=>0)

theorem lift_eval (a : Affine d) (x : X d) : (lift a).eval x=a.eval x := by
  simp [lift,Poly.eval,Affine.eval,bil,dot]

theorem AffineRep.quad {f : X d→Bool} (h : AffineRep f) : QuadRep f := by
  obtain ⟨a,ha⟩:=h;exact ⟨lift a,fun x=>(ha x).trans (lift_eval a x).symm⟩

def combine (a b c : F) (p q : Poly d) : Poly d :=
  poly (a+b*p.c+c*q.c) (fun i=>b*p.l i+c*q.l i)
    (fun i j=>b*p.q i j+c*q.q i j)

theorem combine_eval (a b c : F) (p q : Poly d) (x : X d) :
    (combine a b c p q).eval x=a+b*p.eval x+c*q.eval x := by
  simp only [combine,Poly.eval,poly_c,poly_l,poly_q,dot_add,dot_scale,bil_add,bil_scale]
  ring

def combineAffine (a b c : F) (p q : Affine d) : Affine d :=
  affine (a+b*p.c+c*q.c) (fun i=>b*p.l i+c*q.l i)

theorem combineAffine_eval (a b c : F) (p q : Affine d) (x : X d) :
    (combineAffine a b c p q).eval x=a+b*p.eval x+c*q.eval x := by
  simp only [combineAffine,Affine.eval,affine_c,affine_l,dot_add,dot_scale]
  ring

def base (op : Bool→Bool→Bool) : F := GateRows.bit (op false false)
def left (op : Bool→Bool→Bool) : F := GateRows.bit (op true false)-base op
def right (op : Bool→Bool→Bool) : F := GateRows.bit (op false true)-base op
def cross (op : Bool→Bool→Bool) : F := GateRows.bit (op true true)-base op-left op-right op
def nonlinear (op : Bool→Bool→Bool) : Bool := decide (cross op≠0)

theorem table_eval (op : Bool→Bool→Bool) (a b : Bool) :
    GateRows.bit (op a b)=base op+left op*GateRows.bit a+right op*GateRows.bit b+cross op*GateRows.bit a*GateRows.bit b := by
  cases a <;> cases b <;> simp [base,left,right,cross,GateRows.bit]

theorem affine_binary {f g : X d→Bool} (op : Bool→Bool→Bool) (h : nonlinear op=false)
    (hf : AffineRep f) (hg : AffineRep g) : AffineRep (fun x=>op (f x) (g x)) := by
  have hz:cross op=0:=by simpa [nonlinear] using h
  obtain ⟨a,ha⟩:=hf;obtain ⟨b,hb⟩:=hg
  refine ⟨combineAffine (base op) (left op) (right op) a b,?_⟩
  intro x;rw [table_eval,hz,zero_mul,zero_mul,add_zero,ha,hb,combineAffine_eval]

theorem quadratic_binary {f g : X d→Bool} (op : Bool→Bool→Bool) (h : nonlinear op=false)
    (hf : QuadRep f) (hg : QuadRep g) : QuadRep (fun x=>op (f x) (g x)) := by
  have hz:cross op=0:=by simpa [nonlinear] using h
  obtain ⟨a,ha⟩:=hf;obtain ⟨b,hb⟩:=hg
  refine ⟨combine (base op) (left op) (right op) a b,?_⟩
  intro x;rw [table_eval,hz,zero_mul,zero_mul,add_zero,ha,hb,combine_eval]

theorem product_binary {f g : X d→Bool} (op : Bool→Bool→Bool)
    (hf : AffineRep f) (hg : AffineRep g) : QuadRep (fun x=>op (f x) (g x)) := by
  obtain ⟨a,ha⟩:=hf;obtain ⟨b,hb⟩:=hg
  refine ⟨(combine (base op) (left op) (right op) (lift a) (lift b)).addProduct
    (combineAffine 0 (cross op) 0 a b) b,?_⟩
  intro x
  rw [table_eval,ha,hb,addProduct_eval,combine_eval,lift_eval,lift_eval,combineAffine_eval]
  ring

theorem constant_affine (b : Bool) : AffineRep (d:=d) (fun _=>b) := by
  refine ⟨affine (GateRows.bit b) (fun _=>0),?_⟩
  intro x;simp [Affine.eval,dot]

def localDirty (g : Gate I n) (old : Fin n→Bool) : Bool :=
  match g with
  | .input _ | .constant _=>false
  | .binary op i j=>nonlinear op || old i || old j

def localValid (g : Gate I n) (old : Fin n→Bool) : Bool :=
  match g with
  | .input _ | .constant _=>true
  | .binary op i j=>!(nonlinear op) || !(old i || old j)

def dirty : {n : ℕ}→Program (Gate I) n→(Fin n→Bool)→Fin n→Bool
  | _,.empty,_=>Fin.elim0
  | _,.push p g,c=>
    let old:=dirty p (fun i=>c i.succ)
    Fin.cons (if c 0 then false else localDirty g old) old

def valid : {n : ℕ}→Program (Gate I) n→(Fin n→Bool)→Bool
  | _,.empty,_=>true
  | _,.push p g,c=>valid p (fun i=>c i.succ) && localValid g (dirty p (fun i=>c i.succ))

theorem gate_rep (g : Gate I n) (flags : Fin n→Bool)
    (x : X d→I→Bool) (old : X d→Fin n→Bool)
    (hx : ∀ i,AffineRep (fun y=>x y i))
    (ho : ∀ i,QuadRep (fun y=>old y i) ∧
      (flags i=false→AffineRep (fun y=>old y i)))
    (ok : localValid g flags=true) :
    QuadRep (fun y=>g.value (x y) (old y)) ∧
      (localDirty g flags=false→AffineRep (fun y=>g.value (x y) (old y))) := by
  cases g with
  | input i=>exact ⟨(hx i).quad,fun _=>hx i⟩
  | constant b=>exact ⟨(constant_affine b).quad,fun _=>constant_affine b⟩
  | binary op i j=>
    by_cases hn:nonlinear op=true
    · have clean:flags i=false ∧ flags j=false:=by simpa [localValid,hn] using ok
      refine ⟨product_binary op ((ho i).2 clean.1) ((ho j).2 clean.2),?_⟩
      intro impossible;simp [localDirty,hn] at impossible
    · have hl:nonlinear op=false:=Bool.eq_false_iff.mpr hn
      refine ⟨quadratic_binary op hl (ho i).1 (ho j).1,?_⟩
      intro clean
      have both:flags i=false ∧ flags j=false:=by simpa [localDirty,hl] using clean
      exact affine_binary op hl ((ho i).2 both.1) ((ho j).2 both.2)

theorem representations (p : Program (Gate I) n) (c : Fin n→Bool)
    (x : X d→I→Bool) (z : X d→Sel c→Bool)
    (hx : ∀ i,AffineRep (fun y=>x y i))
    (hz : ∀ i,AffineRep (fun y=>z y i)) (ok : valid p c=true) :
    ∀ j,QuadRep (fun y=>evaluate p c (x y) (z y) j) ∧
      (dirty p c j=false→AffineRep (fun y=>evaluate p c (x y) (z y) j)) ∧
      QuadRep (fun y=>expected p (x y) (evaluate p c (x y) (z y)) j) := by
  induction p with
  | empty=>exact fun j=>Fin.elim0 j
  | @push n p g ih=>
    have oks:valid p (fun i=>c i.succ)=true ∧
        localValid g (dirty p (fun i=>c i.succ))=true:=by simpa only [valid,Bool.and_eq_true] using ok
    have old:=ih (fun i=>c i.succ) (fun y=>tail c (z y))
      (fun i=>hz ⟨i.val.succ,i.property⟩) oks.1
    have now:=gate_rep g (dirty p (fun i=>c i.succ)) x
      (fun y=>evaluate p (fun i=>c i.succ) (x y) (tail c (z y))) hx
      (fun j=>⟨(old j).1,(old j).2.1⟩) oks.2
    intro j
    refine Fin.cases ?_ (fun j=>old j) j
    by_cases cut:c 0=true
    · simpa only [evaluate,expected,dirty,Fin.cons_zero,Fin.cons_succ,dif_pos cut,
        cut,if_true] using And.intro (hz ⟨0,cut⟩).quad
          (And.intro (fun _ : false=false=>hz ⟨0,cut⟩) now.1)
    · have off:c 0=false:=Bool.eq_false_iff.mpr cut
      simpa only [evaluate,expected,dirty,Fin.cons_zero,Fin.cons_succ,dif_neg cut,
        off,Bool.false_eq_true,if_false] using And.intro now.1 (And.intro now.2 now.1)

#print axioms table_eval
#print axioms valid
#print axioms representations
end Paper7.QuadraticVerifier.SelectedDegrees
