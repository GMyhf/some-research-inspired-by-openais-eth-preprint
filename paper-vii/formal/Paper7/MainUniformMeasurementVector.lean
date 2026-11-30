import Paper7.MainUniformScanEntries
import Paper7.NativeValueWordCompare

/-! A local assignment file determines its complete measurement tuple. Each
bounded integer is shifted by D, then written in the exact alphabet width. -/
noncomputable section
namespace Paper7.MainUniform.MeasurementVector
open MainLayout Scope ScanLayout FilterRank Characters MeasurementFiles Numbers Labels ScanEntries
open NativeDfsControl NativeDfsControl.Files MainMeasurements
open scoped BigOperators

def digit (D:ℕ) (y:MainMeasurements.Bounded D):Fin (2*D+1):=⟨(y.val+D).toNat,by have a:=y.property.1;have b:=y.property.2;omega⟩
def alphabet (D:ℕ):MainMeasurements.Bounded D≃Fin (2*D+1) where
  toFun:=digit D
  invFun j:=⟨(j.val:ℤ)-D,by have h:=j.isLt;constructor <;>omega⟩
  left_inv y:=by apply Subtype.ext;dsimp only [digit];have h:=y.property.1;omega
  right_inv j:=by apply Fin.ext;dsimp only [digit];omega

def width (D:ℕ):ℕ:=Nat.clog 2 (2*D+1)
theorem big (D:ℕ):2*D+1≤2^width D:=Nat.le_pow_clog (by decide) _
theorem positive {D:ℕ} (h:0<D):0<width D:=Nat.clog_pos (by decide) (by omega)
theorem width_ {α:Type} (s:α→Word) (D:α→ℕ) (raw:N s D):N s (fun x=>width (D x)):=
  Schedule.log_ s _ (fun _=>Nat.succ_pos _) (plus (mul (const s 2) raw) (const s 1))

structure Query where
  c : Scope.Bounded
  lo : ℕ
  k : ℕ
  t : Fin c.Q
  g : Fin c.r
  x : Finset (Fin (members c t g).card)

namespace Query
def dims (p:Query):Fin 4→ℕ:=![p.lo,p.k,p.t.val,p.g.val]
def row (p:Query):ℕ:= p.c.copies*(badIDs p.c p.lo p.k).card
def h (p:Query):ℕ:=(members p.c p.t p.g).card
def mask (p:Query):Word:=List.ofFn (fun v=>decide (v∈p.x))
def file (p:Query):Word:=pair p.c.raw (pair (tuple p.dims) p.mask)
def y (p:Query) (j:Fin p.row):MainMeasurements.Bounded p.c.Size:=let L:=layout p.c p.lo p.k p.t;measure L.C L.D L.norm p.g p.x j
def number (p:Query) (j:Fin p.row):ℤ:=(digit p.c.Size (p.y j)).val
def data (p:Query):Word:=Words.bank (width p.c.Size) p.row (Words.expansion p.number)

theorem source:Computes file (fun p=>p.c.raw):=(copy file).computes.first
theorem field_ (j:Fin 4):N file (fun p=>p.dims j):=(copy file).computes.second.first.then_ (tuple_field _ j).computes
theorem size_:N file h:=ScanEntries.size_ file Query.c source Query.t Query.g (field_ 2) (field_ 3)
theorem D_:N file (fun p=>p.c.Size):=Walk.size_ file (fun p=>p.c.input) source
theorem row_:N file row:=mul (copies file Query.c source) (height file Query.c source Query.lo Query.k (field_ 0) (field_ 1))

abbrev Item:=Σp:Query,Fin p.row
def src (a:Item):Word:=pair a.1.file (tally a.2.val)
theorem item:Words.Out src (fun a=>width a.1.c.Size) (fun a=>a.1.number a.2):=by
  let w:=fun a:Item=>width a.1.c.Size
  have pr:Computes src (file∘Sigma.fst):=(copy src).computes.first
  have ix:N src (fun a=>a.2.val):=(copy src).computes.second
  have size:=pr.then_ (size_.reindex Sigma.fst)
  have d:=pr.then_ (D_.reindex Sigma.fst)
  have wv:=width_ src _ d
  have wp (a:Item):0<w a:=positive a.1.c.size_pos
  let input:=fun z:Σa:Item,Fin a.1.h=>pair (src z.1) (tally z.2.val)
  have old:Computes input (src∘Sigma.fst):=(copy input).computes.first
  have query:=old.then_ (pr.reindex Sigma.fst)
  let q:=fun z:Σa:Item,Fin a.1.h=>z.1.1
  have f (k:Fin 4):N input (fun z=>(q z).dims k):=query.then_ ((field_ k).reindex q)
  have col:N input (fun z=>z.2.val):=(copy input).computes.second
  have c_:=entry_ input (fun z=>(q z).c) query.first (fun z=>(q z).lo) (fun z=>(q z).k) (w∘Sigma.fst)
    (fun z=>(q z).t) (fun z=>(q z).g) (fun z=>z.1.2) Sigma.snd (f 0) (f 1) (old.then_ (wv.reindex Sigma.fst))
    (fun z=>wp z.1) (f 2) (f 3) (old.then_ (ix.reindex Sigma.fst)) col
  have active_:=bit_ input (fun z=>(q z).h) (fun z v=>decide (v∈(q z).x)) Sigma.snd query.second.second col
  let term:=fun (a:Item) (v:Fin a.1.h)=>if v∈a.1.x then entry a.1.c a.1.lo a.1.k a.1.t a.1.g a.2 v else 0
  have term_:Words.Out input (w∘Sigma.fst) (fun z=>term z.1 z.2):=by
    apply (Taylor.select input (w∘Sigma.fst) _ _ _ active_ c_ (Taylor.zero_ input _ (old.then_ (wv.reindex Sigma.fst)))).congr
    intro z;dsimp only [term,q];simp only [decide_eq_true_eq]
  have total:=add_all src w (fun a=>a.1.h) term wp wv size term_
  have shift:=Words.nat_word src w (fun a=>a.1.c.Size) (fun a=>(show a.1.c.Size<2*a.1.c.Size+1 by omega).trans_le (big _)) wv d
  apply (Words.arithmetic src w _ _ .add total shift).congr;intro a
  have val_:(∑v,term a v)=(a.1.y a.2).val:=by
    simp only [term,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rfl
  dsimp only [Words.operation,number]
  rw [val_];congr 2
  exact (Int.toNat_of_nonneg (show 0≤(a.1.y a.2).val+a.1.c.Size by have h:=(a.1.y a.2).property.1;omega)).symm

theorem computed:Computes file data:=by
  let b:=fun p:Query=>decide (0<p.row)
  apply PermissionBridgeOrdinary.cases_file file data b (lt_ (const file 0) row_)
  · apply (constant _ []).computes.congr;intro p
    have pz:p.val.row=0:=Nat.eq_zero_of_not_pos (of_decide_eq_false p.property)
    symm;apply List.eq_nil_of_length_eq_zero
    simp only [Function.comp_apply,data,Words.size,pz,Nat.zero_mul]
  · let X:={p:Query//b p=true};let f:X→Query:=Subtype.val
    let id_:=fun z:Σp:X,Fin p.val.row=>(⟨z.1.val,z.2⟩:Item)
    exact Words.write (file∘f) (fun p=>width p.val.c.Size) (row∘f) (fun p=>p.val.number) (fun p=>of_decide_eq_true p.property)
      (row_.reindex f) (item.reindex id_)

end Query
end Paper7.MainUniform.MeasurementVector
#print axioms Paper7.MainUniform.MeasurementVector.alphabet
#print axioms Paper7.MainUniform.MeasurementVector.Query.computed
