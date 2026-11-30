import Paper7.NativeDfsDigitWriter

/-! A single bounded row program streams the live address into the
same MSB-first packet/tile/mode file used by the original packet
operator. Finite dimensions can grow independently. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Bank
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeMoment NativeSourceProduct
open NativeDfsSchedule Hardware Rectangle Original ModeLabels SelectedRows WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBarePhysicalField PermissionBareRecordRelation

def ordinalT (R N:Term k):Term (k+3):=
  ((((index (k:=k)).times R.up).up.plus index).times N.up.up).up.plus index

def addressSheet (b u w Q B R N:Term k):Plan k:=
  times B (times R.up (times N.up.up (writeDigit b.up.up.up u.up.up.up w.up.up.up Q.up.up.up (ordinalT R N))))

theorem written_sheet_general (b u w Q pk res modes:Term k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    {a B n E:ℕ} (z:Pairs a B) (d:Fin a) (x:Screened (symbols z d) d.val n E)
    {ws:List ℕ} {t:Slot} {ss:List Slot} (ok:Fits (Q.eval v) ws (t::ss)) (rep:Represents (Q.eval v) ws (t::ss) m)
    (cap:size (Q.eval v)≤C) (done_:ss.length=ws.length) (same:(digits ss).reverse=x.val.val)
    (p_:pk.eval v=B) (r_:res.eval v=2^(d.val+1)) (n_:modes.eval v=n)
    (pU:B≤U) (rU:2^(d.val+1)≤U) (nU:n≤U)
    (grid:Powers m (b.eval v) (u.eval v) C) (bytes:w.eval v≤U) (lim:w.eval v≤u.eval v)
    (qU:Q.eval v≤U) (qu:Q.eval v≤u.eval v) (wide:Q.eval v≤2^w.eval v ∨ NativePhysicalSlots.weight (symbols z d) (address (symbols z d) x.val)<2^w.eval v):
    text_ U m C (addressSheet b u w Q pk res modes) v=
      addressFile z d (address (symbols z d) x.val) (w.eval v):=by
  let β:=address (symbols z d) x.val
  let ex:=addressValue z d β
  change _=blocks B (fun p=>blocks (2^(d.val+1)) (fun r=>indexFile (w.eval v) n (ex p r)))
  apply repeatBlocks _ _ _ _ _ _ B p_ pU
  intro p;apply repeatBlocks _ _ _ _ _ _ (2^(d.val+1)) (by rwa [Term.lifted]) rU
  intro r;apply repeatBlocks _ _ _ _ _ _ n (by rwa [Term.lifted,Term.lifted]) nU
  intro j
  let e:=indexOf p r j;let wv:=extend (extend (extend v p.val) r.val) j.val
  have len:ss.length=(B*2^(d.val+1))*n:=by
    have lhs:=congrArg List.length same;simpa only [List.length_reverse,digits,List.length_map,(feasible x.val).1] using lhs
  let loc:Fin ss.length:=⟨e.val,by rw [len];exact e.isLt⟩
  have oa:(ordinalT res modes).eval wv=loc.val:=by
    change _=e.val;rw [show e.val=(p.val*2^(d.val+1)+r.val)*n+j.val from Original.index_value ..]
    simp only [ordinalT,wv,Term.times_value,Term.plus,Term.eval,Bin.eval,Term.lifted,Public.index_value,r_,n_]
  have val_: (digits ss).reverse[loc.val]'(by simp [digits])=ex p.val r.val j.val:=by
    have got:=number_in_source (symbols z d) x p r j
    have eq:=congrArg (fun l:List ℕ=>l[e.val]?) same
    have left_:e.val<(digits ss).reverse.length:=by simp only [List.length_reverse,digits,List.length_map,len];exact e.isLt
    have right_:e.val<x.val.val.length:=by rw [(feasible x.val).1];exact e.isLt
    change (digits ss).reverse[e.val]?=x.val.val[e.val]? at eq
    rw [List.getElem?_eq_getElem left_,List.getElem?_eq_getElem right_] at eq
    exact (Option.some.inj eq).trans (by simpa only [ex,β,addressValue,dif_pos p.isLt,dif_pos r.isLt,dif_pos j.isLt] using got)
  have one:=source_digit_general (ws:=ws) (t:=t) (ss:=ss) b.up.up.up u.up.up.up w.up.up.up Q.up.up.up (ordinalT res modes) U wv m C
  simp only [wv,Term.lifted] at one
  have bitWidth:Q.eval v≤2^w.eval v ∨ (digits ss).reverse[loc.val]'(by simp [digits])<2^w.eval v:=by
    rcases wide with h|h
    · exact Or.inl h
    · apply Or.inr;rw [val_]
      simpa only [ex,addressValue,dif_pos p.isLt,dif_pos r.isLt,dif_pos j.isLt] using (NativePhysicalSlots.counted (symbols z d) β p r j).trans_lt h
  exact (one ok rep cap done_ loc oa grid bytes lim qU qu bitWidth).trans (congrArg (fun a=>(BitStream.low (w.eval v) a []).reverse) val_)
theorem written_sheet (b u w Q pk res modes:Term k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    {a B n E:ℕ} (z:Pairs a B) (d:Fin a) (x:Screened (symbols z d) d.val n E)
    {ws:List ℕ} {t:Slot} {ss:List Slot} (ok:Fits (Q.eval v) ws (t::ss)) (rep:Represents (Q.eval v) ws (t::ss) m)
    (cap:size (Q.eval v)≤C) (done_:ss.length=ws.length) (same:(digits ss).reverse=x.val.val)
    (p_:pk.eval v=B) (r_:res.eval v=2^(d.val+1)) (n_:modes.eval v=n)
    (pU:B≤U) (rU:2^(d.val+1)≤U) (nU:n≤U)
    (grid:Powers m (b.eval v) (u.eval v) C) (bytes:w.eval v≤U) (lim:w.eval v≤u.eval v)
    (qU:Q.eval v≤U) (qu:Q.eval v≤u.eval v) (wide:Q.eval v≤2^w.eval v):
    text_ U m C (addressSheet b u w Q pk res modes) v=
      addressFile z d (address (symbols z d) x.val) (w.eval v):=
  written_sheet_general b u w Q pk res modes U v m C z d x ok rep cap done_ same p_ r_ n_ pU rU nU grid bytes lim qU qu (Or.inl wide)
end Paper7.NativeDfsBudget.Bank
#print axioms Paper7.NativeDfsBudget.Bank.written_sheet
