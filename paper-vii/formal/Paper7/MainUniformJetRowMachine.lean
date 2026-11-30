import Paper7.MainUniformJetProgram
import Paper7.MainUniformRowArgumentFile

/-! The physical gate writer uses unary local counters and writes binary
predecessor fields and the two actual signed literal words. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation.Writer
open Postfix Dag NativeDfsControl NativeDfsControl.Files NativeBinary Numbers
open CircuitLanguages CircuitLanguages.Preparation

theorem line_ {α:Type} {s:α→Word} {j:α→ℕ} (n:N s j):N s (line∘j):=plus (Numbers.mul (const s 2) n) (const s 1)
theorem stride_ {α:Type} {s:α→Word} {j:α→ℕ} (n:N s j):N s (stride∘j):=Numbers.mul n (line_ n)
theorem anchor_ {α:Type} {s:α→Word} {j i k:α→ℕ} (n:N s j) (tok:N s i) (col_:N s k):N s (fun x=>anchor (j x) (i x) (k x)):=
  plus (Numbers.mul tok (stride_ n)) (Numbers.mul col_ (line_ n))
theorem reg_ {α:Type} {s:α→Word} {j i k:α→ℕ} (n:N s j) (tok:N s i) (col_:N s k):N s (fun x=>reg (j x) (i x) (k x)):=
  plus (anchor_ n tok col_) (Numbers.mul (const s 2) n)
theorem gate_ {α:Type} {s:α→Word} {b i:α→ℕ} (ptr:N s b) (id_:N s i) (room:∀x,i x < 2^b x):
    Computes s (fun x=>(.gate (i x):Atom).bytes (b x)):=
  (constant s [false,true]).computes.append (RowArgument.Query.field_bits s b i room ptr id_)
theorem zero_ {α:Type} {s:α→Word} {w b:α→ℕ} (width:N s w) (pos:∀x,0<w x):
    Computes s (fun x=>(zero (w x)).bytes (b x)):=by
  apply ((constant s [true]).computes.append ((Taylor.zero_ s w width).append (Taylor.one_ s w pos width))).congr
  intro x;simp only [zero,Atom.bytes,Int.cast_zero,Int.cast_one,List.cons_append,List.nil_append]
theorem record_ {α:Type} {s:α→Word} {b:α→ℕ} (op:α→Bool) (a c:α→Atom) (flag:Computes s (fun x=>[op x]))
    (left:Computes s (fun x=>(a x).bytes (b x))) (right:Computes s (fun x=>(c x).bytes (b x))):
    Computes s (fun x=>(⟨op x,a x,c x⟩:Row).bytes (b x)):=flag.append (left.append right)

def isRational:Arg→Bool|.input _=>false|.rational _ _=>true
def index:Arg→ℕ|.input n=>n|_=>0
def num:Arg→Word|.rational n _=>n|_=>[]
def den:Arg→Word|.rational _ d=>d|_=>[]
theorem primary (a:Arg) (h:isRational a=false):a=.input (index a):=by cases a <;>simp_all [isRational,index]
theorem fraction (a:Arg) (h:isRational a=true):a=.rational (num a) (den a):=by cases a <;>simp_all [isRational,num,den]
theorem argTag (a:Arg):a.file=pair [isRational a] (if isRational a then pair (num a) (den a) else tally (index a)):=by cases a <;>rfl

theorem arg_ {α:Type} {s:α→Word} (b:α→ℕ) (a:α→Arg) (w:α→ℕ) (ptr:N s b) (file:Computes s (Arg.file∘a))
    (fit:∀x,(a x).dag.fits (b x) (w x)):Computes s (fun x=>(a x).dag.bytes (b x)):=by
  have parsed:=file.congr (fun x=>argTag (a x))
  apply PermissionBridgeOrdinary.cases_file s _ (isRational∘a) parsed.first
  · let X:={x:α//isRational (a x)=false};let v:X→α:=Subtype.val
    have kind (x:X):a x.val=.input (index (a x.val)):=primary _ x.property
    have id_:N (s∘v) (index∘a∘v):=(parsed.second.reindex v).congr (fun x=>by simp only [Function.comp_apply,v,x.property,Bool.false_eq_true,if_false])
    have safe (x:X):index (a x.val) < 2^b x.val:=by have h:=fit x.val;rw [kind x] at h;exact h
    apply ((constant (s∘v) [false,false]).computes.append (RowArgument.Query.field_bits (s∘v) (b∘v) (index∘a∘v) safe (ptr.reindex v) id_)).congr
    intro x;change _=(a x.val).dag.bytes (b x.val);conv_rhs=>rw [kind x]
    rfl
  · let X:={x:α//isRational (a x)=true};let v:X→α:=Subtype.val
    have lit:Computes (s∘v) (fun x=>pair (num (a x.val)) (den (a x.val))):=
      (parsed.second.reindex v).congr (fun x=>by simp only [Function.comp_apply,v,x.property,if_true])
    apply ((constant (s∘v) [true]).computes.append (lit.first.append lit.second)).congr
    intro x;change _=(a x.val).dag.bytes (b x.val);conv_rhs=>rw [fraction _ x.property]
    rfl

def tokIsOp:Token J→Bool|.leaf _=>false|.op _ _=>true
def vector:Token J→Fin J→Arg|.leaf v=>v|.op _ _=>fun _=>.input 0
def mode:Token J→Bool|.op b _=>b|_=>false
def rightN:Token J→ℕ|.op _ r=>r|_=>0
theorem isLeaf (t:Token J) (h:tokIsOp t=false):t=.leaf (vector t):=by cases t <;>simp_all [tokIsOp,vector]
theorem isOp (t:Token J) (h:tokIsOp t=true):t=.op (mode t) (rightN t):=by cases t <;>simp_all [tokIsOp,mode,rightN]
def tokPayload (t:Token J):Word:=match t with|.leaf v=>Records.serial (List.ofFn (Arg.file∘v))|.op b r=>pair [b] (tally r)
theorem tokTag (t:Token J):t.file=pair [tokIsOp t] (tokPayload t):=by cases t <;>rfl
theorem leafBytes (t:Token J) (h:tokIsOp t=false):tokPayload t=Records.serial (List.ofFn (Arg.file∘vector t)):=by cases t <;>simp_all [tokIsOp,vector,tokPayload]
theorem opBytes (t:Token J) (h:tokIsOp t=true):tokPayload t=pair [mode t] (tally (rightN t)):=by cases t <;>simp_all [tokIsOp,mode,rightN,tokPayload]
end Paper7.MainUniform.JetCompilation.Writer
#print axioms Paper7.MainUniform.JetCompilation.Writer.arg_
