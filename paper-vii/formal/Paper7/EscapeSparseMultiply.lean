import Paper7.MainUniformWordFold
import Paper7.MainSuppliedAlgebra

/-! A polynomial-time ordinary file machine for one dense table product over
the declared dyadic scalar ring. It reads three addressed p-bit factors per
summand and physically folds the two nested sums. -/
noncomputable section
namespace Paper7.EscapeSparse.Multiply
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open scoped BigOperators

abbrev Vec (d:ℕ):=Fin d→ℤ
def block (w:ℕ) {d:ℕ} (f:Vec d):Files.Word:=Words.bank w d (Words.expansion f)
theorem size (w:ℕ) {d:ℕ} (f:Vec d):(block w f).length=d*w:=Words.size ..
def address {d:ℕ} (k i j:Fin d):Fin ((d*d)*d):=finProdFinEquiv (finProdFinEquiv (k,i),j)
def scalar {d:ℕ} (T:Vec ((d*d)*d)) (x y:Vec d) (k:Fin d):ℤ:=
  ∑i,∑j,x i*y j*T (address k i j)

structure Request where
  w:ℕ
  d:ℕ
  wide:0<w
  dim:0<d
  T:Vec ((d*d)*d)
  x:Vec d
  y:Vec d
def Request.raw (p:Request):Files.Word:=pair (tally p.w) (pair (tally p.d)
  (pair (block p.w p.T) (pair (block p.w p.x) (block p.w p.y))))
abbrev K:=Σp:Request,Fin p.d
abbrev I:=Σp:K,Fin p.1.d
abbrev J:=Σp:I,Fin p.1.1.d
def kfile (p:K):Files.Word:=pair p.1.raw (tally p.2.val)
def ifile (p:I):Files.Word:=pair (kfile p.1) (tally p.2.val)
def jfile (p:J):Files.Word:=pair (ifile p.1) (tally p.2.val)
def base (p:J):Request:=p.1.1.1

theorem term:Words.Out jfile (fun p=>(base p).w)
    (fun p=>(base p).x p.1.2*(base p).y p.2*(base p).T (address p.1.1.2 p.1.2 p.2)):=by
  have src:Computes jfile jfile:=(copy jfile).computes
  have orig:Computes jfile (fun p=>(base p).raw):=src.first.first.first
  have w:N jfile (fun p=>(base p).w):=orig.first
  have d:N jfile (fun p=>(base p).d):=orig.second.first
  have k:N jfile (fun p=>p.1.1.2.val):=src.first.first.second
  have i:N jfile (fun p=>p.1.2.val):=src.first.second
  have j:N jfile (fun p=>p.2.val):=src.second
  have t:N jfile (fun p=>(address p.1.1.2 p.1.2 p.2).val):=plus j (mul d (plus i (mul d k)))
  have x:=Words.read jfile _ _ (fun p=>(base p).x) (fun p=>p.1.2) w i orig.second.second.second.first
  have y:=Words.read jfile _ _ (fun p=>(base p).y) Sigma.snd w j orig.second.second.second.second
  have z:=Words.read jfile _ _ (fun p=>(base p).T) (fun p=>address p.1.1.2 p.1.2 p.2) w t orig.second.second.first
  exact Words.arithmetic jfile _ _ _ .mul (Words.arithmetic jfile _ _ _ .mul x y) z

theorem inner:Words.Out ifile (fun p=>p.1.1.w)
    (fun p=>∑ j,p.1.1.x p.2*p.1.1.y j*p.1.1.T (address p.1.2 p.2 j)):=by
  have orig:Computes ifile (fun p=>p.1.1.raw):=(copy ifile).computes.first.first
  exact Words.Fold.apply_ ifile _ _ _ false (fun p=>p.1.1.wide) (fun p=>p.1.1.dim)
    orig.first orig.second.first term

theorem coordinate:Words.Out kfile (fun p=>p.1.w) (fun p=>scalar p.1.T p.1.x p.1.y p.2):=by
  have orig:Computes kfile (fun p=>p.1.raw):=(copy kfile).computes.first
  exact Words.Fold.apply_ kfile _ _ _ false (fun p=>p.1.wide) (fun p=>p.1.dim)
    orig.first orig.second.first inner

theorem file:Computes Request.raw (fun p=>block p.w (scalar p.T p.x p.y)):=
  Words.write Request.raw _ _ _ Request.dim (copy Request.raw).computes.second.first coordinate

theorem semantic {d w:ℕ} {A:Type} [CommRing A] [Algebra (FinitePrecision.Word w) A]
    (b:Module.Basis (Fin d) (FinitePrecision.Word w) A) (T:Vec ((d*d)*d)) (x y:Vec d) (u v:A)
    (table:∀i j k,(T (address k i j):FinitePrecision.Word w)=MainSupplied.constants b i j k)
    (left:∀i,(x i:FinitePrecision.Word w)=b.repr u i) (right:∀i,(y i:FinitePrecision.Word w)=b.repr v i) (k:Fin d):
    (scalar T x y k:FinitePrecision.Word w)=b.repr (u*v) k:=by
  simp only [scalar,Int.cast_sum,Int.cast_mul,table,left,right,MainSupplied.basis_product]
end Paper7.EscapeSparse.Multiply
#print axioms Paper7.EscapeSparse.Multiply.file
#print axioms Paper7.EscapeSparse.Multiply.semantic
