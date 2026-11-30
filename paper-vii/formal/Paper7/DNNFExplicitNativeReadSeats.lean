import Paper7.DNNFExplicitNativeFileRun

/-! Decode the exact segment selected for a literal endpoint from the
returned binary output, including the ordinal within its particular
row/column fiber. Both sides of a same-bucket wire have distinct ranks. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open PermissionExposedFirstFit PermissionExposedPackingBits SourceSeats ExposureSeats

def findOne (q:ℕ) [NeZero q] (f:Fin q→Bool):Fin q:=((List.finRange q).find? f).getD 0
theorem found {q:ℕ} [NeZero q] (f:Fin q→Bool) (u:Fin q) (key:∀j,f j=decide (j=u)):findOne q f=u:=by
  unfold findOne
  generalize eq:(List.finRange q).find? f=x
  cases x with
  | none=>
    have miss:¬f u=true:=List.find?_eq_none.mp eq u (List.mem_finRange u)
    exact False.elim (miss (by rw [key];simp))
  | some j=>exact of_decide_eq_true (by rw [←key];exact List.find?_some eq)

def heightOf (R:ℕ) (f:ℕ→Bool):=((List.range R).filter f).length
theorem height_read (R x:ℕ) (f:ℕ→Bool) (fits:x≤R) (tag:∀t<R,f t=decide (t<x)):heightOf R f=x:=by
  have eq:(List.range R).filter f=(List.range R).filter (fun t=>decide (t<x)):=by
    apply List.filter_congr;intro t ht;exact tag t (List.mem_range.mp ht)
  have split:R=x+(R-x):=by omega
  have left:(List.range x).filter (fun t=>decide (t<x))=List.range x:=by
    apply List.filter_eq_self.mpr;intro t ht;exact decide_eq_true (List.mem_range.mp ht)
  have right:((List.range (R-x)).map (x+·)).filter (fun t=>decide (t<x))=[]:=by
    apply List.filter_eq_nil_iff.mpr;intro t ht
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp ht;simp
  rw [heightOf,eq,split,List.range_add,List.filter_append,left];rw [right,List.append_nil,List.length_range]

def point (a K q R i h c t:ℕ):=a+PermissionExposedPackingBits.place (2*K*q) q R i h c t
def sourceSide (m:ℤ→Bool) (a q i:ℕ) [NeZero q] (b:Bool):Fin q:=
  findOne q (fun c=>m (a+data 0 q i b.toNat c.val:ℕ))
def column (m:ℤ→Bool) (a K q R i:ℕ) [NeZero q]:Fin q:=findOne q (fun c=>m (point a K q R i 1 c.val 0))
def before (m:ℤ→Bool) (a K q R:ℕ) (row col:Fin q):ℕ→ℕ
  | 0=>0
  | i+1=>heightOf R (fun t=>m (point a K q R i (row.val+2) col.val t))
def rank (m:ℤ→Bool) (a K q R i:ℕ) [NeZero q] (b:Bool):ℕ:=
  let u:=sourceSide m a q i false;let v:=sourceSide m a q i true
  before m a K q R (if b then v else u) (column m a K q R i) i+offset (u,v) b

variable {q:ℕ} [NeZero q] {R K a:ℕ} {es:ℕ→Pair q} {m:ℤ→Bool}
theorem side_read (h:returned R K a es m) (i:Fin K) (b:Bool):
    sourceSide m a q i.val b=PermissionExposedFirstFit.owner (es i.val) b:=found _ _ (fun j=>h.2 _ i.isLt j b)
theorem col_read (h:returned R K a es m) (positive:0<R) (i:Fin K):column m a K q R i.val=color R es i.val:=by
  apply found;intro j
  have v:=h.1 i i.isLt 1 (by omega) j 0 positive
  simpa [point,values,j.isLt] using v

theorem prev_read (h:returned R K a es m) (i:ℕ) (inside:i≤K) (r c:Fin q) (fit:state R es i r c≤R):
    before m a K q R r c i=state R es i r c:=by
  cases i with
  | zero=>rfl
  | succ i=>
    apply height_read _ _ _ fit;intro t ht
    have v:=h.1 i (by omega) (r.val+2) (by have:=r.isLt;omega) c t ht
    simpa [point,values,c.isLt,r.isLt] using v

theorem rank_read (h:returned R K a es m) (positive:0<R) (i:Fin K) (b:Bool)
    (safe:∀r c:Fin q,state R es i.val r c≤R):rank m a K q R i.val b=ordinal R es i.val b:=by
  simp only [rank,side_read h i,col_read h positive i]
  change before m a K q R (PermissionExposedFirstFit.owner (es i.val) b) (color R es i.val) i.val+offset (es i.val) b=_
  rw [prev_read h _ i.isLt.le _ _ (safe ..)];rfl

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.rank_read
