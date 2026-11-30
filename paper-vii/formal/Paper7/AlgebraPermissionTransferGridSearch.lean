import Paper7.AlgebraPermissionTransferRankPolynomial

/-! Fixed bounded loops materialize the actual sample and exponent
indices behind a requested numerical table address. Exactly one
branch emits its physical body at each valid row or column. -/
namespace Paper7.PermissionTransferGridSearch
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferRank PermissionTransferRankList PermissionTransferRankPolynomial PermissionTransferTables PermissionTransferIndices

def first_ (u:ℕ):Term (u+3):=.var (Fin.last u).castSucc.castSucc
def second_ (u:ℕ):Term (u+3):=.var (Fin.last (u+1)).castSucc
def third_ (u:ℕ):Term (u+3):=.var (Fin.last (u+2))
def put (p:Fin u→ℕ) (s:Axes):Fin (u+3)→ℕ:=extend (extend (extend p s.1) s.2.1) s.2.2
def gridT (h:Term u) (body:Family (u+3)):Family u:=let n:=h.plus (.constant 1)
  .each n (.each n.up (.each n.up.up body))
def flat (h:ℕ) (s:Axes):ℕ:=s.2.2+(h+1)*s.2.1+((h+1)*(h+1))*s.1
def flatT (h i j k:Term u):=let n:=h.plus (.constant 1)
  (k.plus (n.times j)).plus ((n.times n).times i)
def rowT (h row:Term u) (body:Family (u+3)):Family u:=
  gridT h (.branch (flatT h.up.up.up (first_ u) (second_ u) (third_ u)) row.up.up.up body .empty)
def colT (h col:Term u) (body:Family (u+3)):Family u:=let m:=h.up.up.up
  let i:=first_ u;let j:=second_ u;let k:=third_ u
  gridT h (.branch (((i.plus j).plus k).minus m) (.constant 0)
    (.branch (sixT m i j k) ((Term.constant 6).times col.up.up.up) body .empty) .empty)

theorem grid_values (h:Term u) (body:Family (u+3)) (p:Fin u→ℕ):(gridT h body).rows p=
    (full (h.eval p)).flatMap fun s=>body.rows (put p s):=by
  simp only [gridT,Family.rows,Term.lifted,Term.plus,Term.eval,Bin.eval,full,List.flatMap_assoc,List.flatMap_map,put]

theorem one {α β:Type} [DecidableEq α] (L:List α) (x:α) (body:α→List β) (nd:L.Nodup) (hx:x∈L):
    (L.flatMap fun t=>if t=x then body t else [])=body x:=by
  induction L with
  | nil=>simp at hx
  | cons a l ih=>
    obtain ⟨no,nod⟩:=List.nodup_cons.mp nd
    by_cases e:a=x
    · subst a
      have z:(l.flatMap fun t=>if t=x then body t else [])=[]:=by
        apply List.flatMap_eq_nil_iff.mpr
        intro t mt; rw [if_neg (show t≠x from fun eq=>no (eq ▸ mt))]
      simp [z]
    · have mem:x∈l:=(List.mem_cons.mp hx).resolve_left (Ne.symm e)
      simp only [List.flatMap_cons,if_neg e,List.nil_append,ih nod mem]

theorem full_nodup (h:ℕ):(full h).Nodup:=by
  rw [←grid_map];exact (grid_nodup h).map (PermissionTransferRankOffset.natural_inj h)
theorem full_mem {h:ℕ} (s:Sample h):natural s∈full h:=by rw [←grid_map];exact List.mem_map.mpr ⟨s,grid_all _,rfl⟩

theorem flat_actual (h:ℕ) (s:Sample h):flat h (natural s)=((axes h).symm s).val:=rfl
theorem row_pick {h:ℕ} (r:Fin (nrow h)) (s:Axes) (mem:s∈full h):
    flat h s=r.val ↔ s=natural (axes h r):=by
  rw [←grid_map] at mem
  obtain ⟨t,_,rfl⟩:=List.mem_map.mp mem
  rw [flat_actual,←Fin.ext_iff]
  exact ⟨fun e=>congrArg natural (((axes h).symm_apply_eq).mp e),fun e=>(axes h).symm_apply_eq.mpr (PermissionTransferRankOffset.natural_inj h e)⟩

theorem col_pick {h:ℕ} (c:Fin (ncol h)) (s:Axes):
    (s.1+s.2.1+s.2.2≤h ∧ six h s.1 s.2.1 s.2.2=6*c.val) ↔ s=natural (get c).val:=by
  constructor
  · rintro ⟨ok,eq⟩
    rw [formula _ _ _ _ ok] at eq
    have ix:PermissionTransferRankOffset.ordinal h s.1 s.2.1 s.2.2=c.val:=by omega
    have at_:=PermissionTransferRankOffset.found h s.1 s.2.1 s.2.2 ok
    rw [ix,←triangular,List.getElem?_map,List.getElem?_eq_getElem c.isLt] at at_
    exact (Option.some.inj at_).symm
  · rintro rfl
    exact ⟨(get c).property,PermissionTransferRankPolynomial.original c⟩

theorem row_value (h r:Term u) (body:Family (u+3)) (p:Fin u→ℕ) (hr:r.eval p<nrow (h.eval p)):
    (rowT h r body).rows p=body.rows (put p (natural (axes (h.eval p) ⟨r.eval p,hr⟩))):=by
  let n:=h.eval p;let row:Fin (nrow n):=⟨r.eval p,hr⟩
  rw [rowT,grid_values,←one (full n) (natural (axes n row)) (fun t=>body.rows (put p t)) (full_nodup _) (full_mem _)]
  apply List.flatMap_congr;intro s hs
  simp only [Family.rows,flatT,put,Term.lifted,Term.plus,Term.times_value,Term.eval,Bin.eval,first_,second_,third_,extend,
    Fin.lastCases_last,Fin.lastCases_castSucc]
  change (if flat n s=row.val then _ else _)=(if s=natural (axes n row) then _ else _)
  simp only [row_pick row s hs]

theorem col_value (h c:Term u) (body:Family (u+3)) (p:Fin u→ℕ) (hc:c.eval p<ncol (h.eval p)):
    (colT h c body).rows p=body.rows (put p (natural (get ⟨c.eval p,hc⟩).val)):=by
  let n:=h.eval p;let col:Fin (ncol n):=⟨c.eval p,hc⟩
  rw [colT,grid_values,←one (full n) (natural (get col).val) (fun t=>body.rows (put p t)) (full_nodup _) (full_mem _)]
  apply List.flatMap_congr;intro s _
  simp only [Family.rows,evaluated,put,Term.lifted,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,first_,second_,third_,extend,
    Fin.lastCases_last,Fin.lastCases_castSucc,Nat.sub_eq_zero_iff_le]
  change (if s.1+s.2.1+s.2.2≤n then (if six n s.1 s.2.1 s.2.2=6*col.val then _ else []) else [])=
    (if s=natural (get col).val then _ else [])
  by_cases ok:s.1+s.2.1+s.2.2≤n
  · by_cases eq:six n s.1 s.2.1 s.2.2=6*col.val
    · have same: s=natural (get col).val:=(col_pick col s).mp ⟨ok,eq⟩
      simp only [if_pos ok,if_pos eq,if_pos same]
    · have ne:s≠natural (get col).val:=fun v=>eq ((col_pick col s).mpr v).2
      simp only [if_pos ok,if_neg eq,if_neg ne]
  · have ne:s≠natural (get col).val:=fun v=>ok ((col_pick col s).mpr v).1
    simp only [if_neg ok,if_neg ne]

#print axioms row_value
#print axioms col_value
end Paper7.PermissionTransferGridSearch
