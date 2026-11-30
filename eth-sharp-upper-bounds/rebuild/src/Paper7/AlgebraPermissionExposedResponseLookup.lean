import Paper7.AlgebraPermissionExposedResponseAtlas

/-! Each position of an output frame tests the measured row number,
its genuine beginning, and the occupation of the corresponding raw
token. The final data bit can be zero without losing its position. -/
namespace Paper7.PermissionExposedResponseLookup
open PermissionExposedPairStream PermissionExposedResponseTokens PermissionExposedResponseAtlas
  PermissionExposedCompactRank PermissionBareVacancyLookup PermissionBareRecordRelation
  WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public
open scoped Classical

def rankR (b n i j:Term d):Rel d:=.read (rankSite b n i j)
def zeroR (a:Term d):Rel d:=.pure_ (.eq a (.constant 0))
def startR (b n i j:Term d):Rel d:=
  .and (rankR b n i j) (.or (zeroR i) (.read (b.plus (i.minus (.constant 1)))))
def keptR (b n i j:Term d):Rel d:=.and (rankR b n i j) (.not (.read (b.plus i)))
def readR (datum:Bool) (src b n j i col:Term d):Rel d:=
  let q:=i.plus col
  .and (startR b n i j) (.and (keptR b n q j) (if datum then .read (data src q) else zeroR (.constant 0)))
def get (datum:Bool) (src b n j col:Term d):Rel d:=.ex n (readR datum src.up b.up n.up j.up index col.up)

theorem rank_ (b n i j:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (T:ℕ)
    (atlas:Table (b.eval v) (n.eval v) m f) (end_:finish (b.eval v) (n.eval v)≤T)
    (ii:i.eval v≤n.eval v) (jj:j.eval v≤n.eval v):
    (rankR b n i j).holds v m T ↔ rank f (i.eval v)=j.eval v:=by
  let a:=((b.eval v+n.eval v+1)+(n.eval v+1));let N:=n.eval v
  have where_:(rankSite b n i j).eval v=PermissionExposedShiftMachine.spot a (N+1) (i.eval v) (j.eval v):=PermissionExposedShiftMachine.located ..
  have small:(rankSite b n i j).eval v<T:=by
    rw [where_];apply LT.lt.trans_le _ end_
    simpa only [Nat.one_mul] using Cuboid.inside a (N+1) 1 (N+1) (i.eval v) 0 (j.eval v) (by omega) (by decide) (by omega)
  change (_<T ∧ m _=true)↔_
  rw [and_iff_right small,where_,atlas.2 _ ii _ jj,decide_eq_true_eq];exact eq_comm

theorem flag_ (b n i:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (T:ℕ)
    (atlas:Table (b.eval v) (n.eval v) m f) (lim:finish (b.eval v) (n.eval v)≤T) (ii:i.eval v<n.eval v):
    (Rel.read (b.plus i)).holds v m T ↔ f (i.eval v)=true:=by
  change (b.eval v+i.eval v<T ∧ m (b.eval v+i.eval v:ℕ)=true)↔_
  dsimp only [PermissionBareVacancyLookup.finish] at lim
  rw [and_iff_right (by omega:b.eval v+i.eval v<T),atlas.1 _ ii]

theorem start_ (b n i j:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (T:ℕ)
    (atlas:Table (b.eval v) (n.eval v) m f) (lim:finish (b.eval v) (n.eval v)≤T)
    (ii:i.eval v<n.eval v) (jj:j.eval v≤n.eval v):
    (startR b n i j).holds v m T ↔ Start f (j.eval v) (i.eval v):=by
  change ((rankR b n i j).holds v m T ∧ (i.eval v=0∨(Rel.read (b.plus (i.minus (.constant 1)))).holds v m T))↔_
  rw [rank_ b n i j v m f T atlas lim ii.le jj,flag_ b n (i.minus (.constant 1)) v m f T atlas lim (by change i.eval v-1<n.eval v;omega)]
  rfl
theorem kept (b n i j:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (T:ℕ)
    (atlas:Table (b.eval v) (n.eval v) m f) (lim:finish (b.eval v) (n.eval v)≤T)
    (ii:i.eval v<n.eval v) (jj:j.eval v≤n.eval v):
    (keptR b n i j).holds v m T ↔ rank f (i.eval v)=j.eval v ∧ f (i.eval v)=false:=by
  change ((rankR b n i j).holds v m T ∧ ¬(Rel.read (b.plus i)).holds v m T)↔_
  rw [rank_ b n i j v m f T atlas lim ii.le jj,flag_ b n i v m f T atlas lim ii,Bool.not_eq_true]
theorem get_ (datum_:Bool) (src b n j col:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (T r S:ℕ) (xs:ℕ→List Bool)
    (nv:n.eval v=r*(S+1)) (row:j.eval v<r) (cl:col.eval v≤S) (fit:∀i<r,(xs i).length≤S)
    (input:Raw (src.eval v) (n.eval v) (tokens xs r) m) (lo:src.eval v+2*n.eval v≤b.eval v)
    (atlas:Table (b.eval v) (n.eval v) m (stop_ (tokens xs r))) (lim:finish (b.eval v) (n.eval v)≤T):
    (get datum_ src b n j col).holds v m T ↔ col.eval v<(xs (j.eval v)).length ∧
      (datum_=false ∨ (xs (j.eval v))[col.eval v]?.getD false=true):=by
  let ps:=tokens xs r;let f:=stop_ ps;let a:=loc xs (j.eval v);let x:=col.eval v
  have jr:j.eval v≤n.eval v:=row.le.trans (nv ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have alim:=bound xs r S fit (j.eval v) row.le
  have nxt:(j.eval v+1)*(S+1)≤n.eval v:=nv ▸ Nat.mul_le_mul_right _ row
  have span:a+x<n.eval v:=by rw [Nat.succ_mul] at nxt;change loc xs (j.eval v)+col.eval v<_;omega
  have before (i:ℕ) (hi:i<n.eval v):
      (startR b.up n.up (index (k:=d)) j.up).holds (extend v i) m T ↔ i=a:=by
    let t:=extend v i
    have q:=start_ b.up n.up (index (k:=d)) j.up t m f T (by simpa only [t,Term.lifted] using atlas)
      (by simpa only [t,Term.lifted] using lim) (by simpa only [t,index_value,Term.lifted] using hi) (by simpa only [t,Term.lifted] using jr)
    rw [index_value,Term.lifted] at q
    exact q.trans ⟨fun h=>unique h (actual_start xs row.le),fun eq=>eq ▸ actual_start xs row.le⟩
  have after {i:ℕ} (eq:i=a):
      let t:=extend v i;let u:=(index (k:=d)).plus col.up
      (keptR b.up n.up u j.up).holds t m T ↔ x<(xs (j.eval v)).length:=by
    dsimp only
    let t:=extend v i;let u:=(index (k:=d)).plus col.up
    have uv:u.eval t=a+x:=by change (index (k:=d)).eval t+col.up.eval t=_;rw [index_value,Term.lifted,eq]
    have k:=kept b.up n.up u j.up t m f T (by simpa only [t,Term.lifted] using atlas) (by simpa only [t,Term.lifted] using lim)
      (by rw [uv,Term.lifted];exact span) (by simpa only [t,Term.lifted] using jr)
    rw [uv,Term.lifted] at k;exact k.trans (active xs row x)
  have value {i:ℕ} (eq:i=a) (live:x<(xs (j.eval v)).length):
      let t:=extend v i;let u:=(index (k:=d)).plus col.up
      ((if datum_ then Rel.read (data src.up u) else zeroR (.constant 0)).holds t m T) ↔
        datum_=false ∨ (xs (j.eval v))[x]?.getD false=true:=by
    dsimp only
    let t:=extend v i;let u:=(index (k:=d)).plus col.up
    have uv:u.eval t=a+x:=by change (index (k:=d)).eval t+col.up.eval t=_;rw [index_value,Term.lifted,eq]
    cases datum_
    · change (0=0)↔_;simp
    · change ((data src.up u).eval t<T ∧ m ((data src.up u).eval t)=true)↔_
      have digit: m (src.eval v+2*(a+x)+1:ℕ)=(xs (j.eval v))[x]:=(input _ span).2.trans (congrArg Prod.snd (datum xs row live))
      rw [data_at,Term.lifted,uv,digit,List.getElem?_eq_getElem live]
      dsimp only [PermissionBareVacancyLookup.finish] at lim;simp only [Bool.true_eq_false,Option.getD_some,false_or]
      exact and_iff_right (by omega)
  change (∃i<n.eval v,(_∧_∧_))↔_
  constructor
  · rintro ⟨i,hi,begin_,on_,raw_⟩;have eq:=(before i hi).mp begin_;have hit:=(after eq).mp on_
    exact ⟨hit,(value eq hit).mp raw_⟩
  · rintro ⟨hit,raw_⟩
    have in_:a<n.eval v:=by omega
    exact ⟨a,in_,(before a in_).mpr rfl,(after rfl).mpr hit,(value rfl hit).mpr raw_⟩

#print axioms get_
end Paper7.PermissionExposedResponseLookup
