import CanonicalUnusedCount
import SharpFlowerResourcePoly
import SharpFlowerLeafRenderer
import SharpFlowerConditionalKernel
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt


set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalIngress
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpUpper.Canonical (unary encodeList serial)
open SharpUpper.Canonical.Loop
open SharpUpper.Canonical.Physical.CPCursor

/-- At this boundary the context word is the unary candidate including
its terminating zero. Comparing its length to another unary word is
exact code equality, not equality of variable indices alone. -/
private theorem exact_literal :
    Prints (fun x : Word×ℕ=>pair x.1 (unary x.2))
      (fun x=>[decide (x.1.length=(unary x.2).length)]) := by
  let s := fun x : Word×ℕ=>pair x.1 (unary x.2)
  have f : Prints s Prod.fst := fst_ _ _
  have g : Prints s (fun x=>unary x.2) := snd_ _ _
  have d := (f.both g).then_ (difference Prod.fst (fun x:Word×ℕ=>unary x.2))
  have e := (g.both f).then_ (difference (fun x:Word×ℕ=>unary x.2) Prod.fst)
  apply ((d.append e).ifEmpty (constant s [true]) (constant s [false])).congr
  intro x
  simp only [List.length_append,tally,List.length_replicate]
  by_cases h : x.1.length=(unary x.2).length
  · simp [h]
  · simp [h]
    omega

theorem computes_code_hit :
    Computes (fun x : ℕ×List ℕ=>pair (unary x.1) (encodeList unary x.2))
      (fun x=>[decide (x.1∈x.2)]) := by
  let pred (ctx : Word) (v : ℕ) := [decide (ctx.length=(unary v).length)]
  let f := fun x : ℕ×List ℕ=>(unary x.1,x.2)
  let g := fun x : ℕ×List ℕ=>x.2.map (fun c=>decide (x.1=c))
  have stream := (computes_context_map 0 unary pred exact_literal.computes).reindex f
  have vv : Computes (fun x : ℕ×List ℕ=>pair (unary x.1) (encodeList unary x.2))
      (fun x=>serial ((g x).map (fun b=>[b]))) := by
    apply stream.congr
    intro x
    dsimp only [f,pred,g]
    simp only [List.map_map,Function.comp_apply,unary,SharpUpper.Canonical.tally,List.length_append,
      List.length_replicate,List.length_singleton,Nat.add_right_cancel_iff]
    rfl
  apply (vv.then_ (prints_any_serial.reindex g).computes).congr
  intro x
  change [((g x).any id)]=[decide (x.1∈x.2)]
  apply congrArg (fun b=>[b])
  apply Bool.eq_iff_iff.mpr
  simp only [g,List.any_map,List.any_eq_true,Function.comp_apply,id_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact h
  · intro h
    exact ⟨x.1,h,rfl⟩

def swapCode (j : ℕ) : ℕ := if j%2=0 then j+1 else j-1

/-- Physical polarity switch between the two exact conventions. -/
theorem prints_swapCode : Prints tally (fun j=>unary (swapCode j)) := by
  have raw : Prints tally unary := (copy tally).append (constant tally [false])
  have oddBit := raw.then_ ((parityScan.prints.reindex unary).congr parity_sem)
  have flag := oddBit.then_ (substitute (fun j : ℕ=>[decide (j%2=1)]) (fun b=>if b then [true] else []))
  have plus : Prints tally (fun j : ℕ=>unary (j+1)) := (copy tally).successor.append (constant tally [false])
  have minusT : Prints tally (fun j : ℕ=>tally (j-1)) :=
    ((copy tally).both (constant tally [true])).then_ (difference tally (fun _=>[true])) |>.congr
      (by intro j; simp [tally])
  have minus : Prints tally (fun j : ℕ=>unary (j-1)) := minusT.append (constant tally [false])
  apply (flag.ifEmpty plus minus).congr
  intro j
  by_cases e:j%2=0
  · simp [swapCode,e]
  · have n:j%2=1 := by omega
    simp [swapCode,n]

#print axioms computes_code_hit
#print axioms prints_swapCode
end ETHSharpOuter.SparseDfs.Flower.CanonicalIngress




end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalIngress
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpUpper.Canonical (unary encodeList)
open SharpUpper.Canonical.Loop

abbrev EncodedRow := List ℕ
abbrev MaskState := ℕ×ℕ×EncodedRow×Word

def lane (r : EncodedRow) (j : ℕ) : Bool := decide (swapCode j∈r)
def rowPrefix (r : EncodedRow) (j : ℕ) : Word := (List.range j).map (lane r)
def rowWord (n : ℕ) (r : EncodedRow) : Word := rowPrefix r (2*n)
def rowPayload (r : EncodedRow) : Word := encodeList unary r
def scanWord (j rem : ℕ) (r : EncodedRow) (acc : Word) : Word :=
  pair (rowPayload r) (pair (tally j) (pair (tally rem) acc))
def MaskState.file (s : MaskState) : Word := scanWord s.1 s.2.1 s.2.2.1 s.2.2.2
def MaskState.advance (s : MaskState) : MaskState :=
  (s.1+1,s.2.1-1,s.2.2.1,s.2.2.2++if s.2.1=0 then [] else [lane s.2.2.1 s.1])

private theorem pair_len_1 (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

private theorem measured_tick :
    Computes (fun s : MaskState=>false::s.file)
      (fun s => decide (s.2.1=0)::s.advance.file) := by
  let src := fun s : MaskState=>false::s.file
  have p : Prints src MaskState.file := dropOne (fun _ : MaskState=>false) MaskState.file
  have r : Prints src (fun s=>rowPayload s.2.2.1) := p.first
  have i : Prints src (fun s=>tally s.1) := p.second.first
  have rem : Prints src (fun s=>tally s.2.1) := p.second.second.first
  have acc : Prints src (fun s=>s.2.2.2) := p.second.second.second
  have ix := i.then_ (prints_swapCode.reindex (fun s : MaskState=>s.1))
  have bit : Computes src (fun s=>[lane s.2.2.1 s.1]) :=
    (ix.both r).computes.then_ (computes_code_hit.reindex (fun s : MaskState=>(swapCode s.1,s.2.2.1)))
  have nextA : Computes src (fun s=>s.2.2.2++if s.2.1=0 then [] else [lane s.2.2.1 s.1]) := by
    apply (Computes.selectEmpty rem.computes acc.computes (acc.computes.append bit)).congr
    intro s
    by_cases h:s.2.1=0 <;> simp[tally,h]
  have nextR : Prints src (fun s=>tally (s.2.1-1)) :=
    ((rem.both (constant src [true])).then_ (difference (fun s:MaskState=>tally s.2.1) (fun _=>[true]))).congr
      (by intro s; simp [tally])
  have done_ : Prints src (fun s=>[decide (s.2.1=0)]) := by
    apply (rem.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    by_cases h:s.2.1=0 <;> simp[tally,h]
  exact done_.computes.append
    (r.computes.both (i.successor.computes.both (nextR.computes.both nextA)))

/-- Dynamic-width literal-mask writer; the variable (2n) is read on
tape, not part of the fixed ordinary controller or compile-time type. -/
theorem computes_mask :
    Computes (fun a : ℕ×EncodedRow=>pair (tally a.1) (rowPayload a.2))
      (fun a=>rowPrefix a.2 a.1) := by
  let states := fun (a : ℕ×EncodedRow) j => scanWord j (a.1-j) a.2 (rowPrefix a.2 (min a.1 j))
  let count := fun (a : ℕ×EncodedRow)=>a.1+1
  have step :
      Computes (fun p : Σ a, Fin (count a)=>false::states p.1 p.2.val)
        (fun p=>decide (p.2.val+1=count p.1)::states p.1 (p.2.val+1)) := by
    let f := fun p : Σ a, Fin (count a)=>(p.2.val,p.1.1-p.2.val,p.1.2,rowPrefix p.1.2 (min p.1.1 p.2.val))
    apply (measured_tick.reindex f).congr
    intro ⟨⟨n,row⟩,j⟩
    have nle : j.val≤n := Nat.le_of_lt_succ j.isLt
    have stop : (n-j.val=0)↔j.val+1=count (n,row) := by dsimp [count];omega
    have advance : n-j.val-1=n-(j.val+1) := by omega
    have extend : rowPrefix row (min n j.val)++(if n-j.val=0 then [] else [lane row j.val])=
        rowPrefix row (min n (j.val+1)) := by
      by_cases h:j.val=n
      · simp [h]
      · rw [if_neg (by omega),min_eq_right nle,min_eq_right (by omega)]
        simp [rowPrefix,List.range_succ]
    change decide (n-j.val=0)::scanWord (j.val+1) (n-j.val-1) row
      (rowPrefix row (min n j.val)++(if n-j.val=0 then [] else [lane row j.val])) =
      decide (j.val+1=count (n,row))::scanWord (j.val+1) (n-(j.val+1)) row
        (rowPrefix row (min n (j.val+1)))
    rw [advance,extend,show decide (n-j.val=0)=decide (j.val+1=count (n,row)) by simp [stop]]
  have base (a : ℕ×EncodedRow) : a.1+(rowPayload a.2).length≤(states a 0).length := by
    simp [states,scanWord,pair_len_1,tally,rowPrefix]
    omega
  have loop := computes_trajectory count states (fun _=>Nat.zero_lt_succ _) (B:=8) (e:=1)
    (by intro a;have h:=base a;simp [count,pow_one];omega)
    (by
      intro a j hj
      have h:=base a
      have jle : j≤a.1+1 := hj
      change (scanWord j (a.1-j) a.2 (rowPrefix a.2 (min a.1 j))).length≤_
      simp only [scanWord,pair_len_1,tally,List.length_replicate,rowPrefix,List.length_map,List.length_range,pow_one]
      omega) step
  let src := fun a : ℕ×EncodedRow=>pair (tally a.1) (rowPayload a.2)
  have n : Prints src (fun a=>tally a.1) := fst_ _ _
  have row : Prints src (fun a=>rowPayload a.2) := snd_ _ _
  have start : Computes src (fun a=>states a 0) := by
    apply (row.both ((constant src []).both (n.both (constant src [])))).computes.congr
    intro a
    simp [states,scanWord,rowPrefix,tally]
  have finish : Computes (fun a=>states a (count a)) (fun a=>rowPrefix a.2 a.1) := by
    let final_ := fun a : ℕ×EncodedRow=>scanWord (a.1+1) 0 a.2 (rowPrefix a.2 a.1)
    have h : Computes final_ (fun a=>rowPrefix a.2 a.1) := (copy final_).computes.second.second.second
    have eq (a : ℕ×EncodedRow) : states a (count a)=final_ a := by simp [states,count,final_]
    obtain ⟨D,o,A,e,h⟩:=h
    exact ⟨D,o,A,e,by intro a;dsimp only;rw [eq a];exact h a⟩
  exact (start.then_ loop).then_ finish

#print axioms computes_mask
end ETHSharpOuter.SparseDfs.Flower.CanonicalIngress

end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalIngress
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpUpper.Canonical (Rows source unary encodeList serial)
open SharpUpper.Canonical.Loop
open SharpUpper.Canonical.Physical.CPCursor

def sourceSlots (n : ℕ) (r : EncodedRow) : Finset (Fin (2*n)) :=
  Finset.univ.filter (fun i=>i.val∈r)

def rowsMask (n : ℕ) (rs : Rows) : List (Finset (Fin (2*n))) :=
  rs.map (fun r=>Polarity.corrected (sourceSlots n r))
def logicalForm (n : ℕ) (rs : Rows) : Form (Fin n) :=
  Polarity.sourceForm (rs.map (sourceSlots n))
def bare (x : ℕ×Rows) : BareRaw := ⟨x.1,rowsMask x.1 x.2⟩

private theorem swap_numeric (n : ℕ) (j : Fin (2*n)) :
    (Polarity.swap n j).val=swapCode j.val := by
  let i : Fin n := ⟨j.val/2,by have z:=j.isLt;omega⟩
  by_cases h:j.val%2=0
  · have ej : j=evenLit i := Fin.ext (by change j.val=i.val+i.val;dsimp [i];omega)
    have same : (oddLit i).val=j.val+1 := by change i.val+i.val+1=j.val+1;dsimp [i];omega
    rw [swapCode,if_pos h,←same,ej,Polarity.swap_even]
  · have ej : j=oddLit i := Fin.ext (by change j.val=i.val+i.val+1;dsimp [i];omega)
    have same : (evenLit i).val=j.val-1 := by change i.val+i.val=j.val-1;dsimp [i];omega
    rw [swapCode,if_neg h,←same,ej,Polarity.swap_odd]

private theorem swapCode_twice (j : ℕ) : swapCode (swapCode j)=j := by
  by_cases h:j%2=0
  · have e:(j+1)%2≠0 := by omega
    simp [swapCode,h,e]
  · have e:(j-1)%2=0 := by omega
    have z:1≤j := by omega
    simp [swapCode,h,e,Nat.sub_add_cancel z]

private theorem swap_twice (n : ℕ) (j : Fin (2*n)) :
    Polarity.swap n (Polarity.swap n j)=j := by
  apply Fin.ext
  rw [swap_numeric,swap_numeric,swapCode_twice]

theorem local_slot_member (n : ℕ) (r : EncodedRow) (j : Fin (2*n)) :
    j∈Polarity.corrected (sourceSlots n r) ↔ swapCode j.val∈r := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩:=Finset.mem_map.mp h
    have ie : i.val∈r := (Finset.mem_filter.mp hi).2
    have k : Polarity.swap n j=i := by rw [←e];exact swap_twice n i
    rw [←swap_numeric,k]
    exact ie
  · intro h
    apply Finset.mem_map.mpr
    refine ⟨Polarity.swap n j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,swap_twice n j⟩
    rwa [swap_numeric]

theorem word_sem (n : ℕ) (r : EncodedRow) :
    rowWord n r=bits (Polarity.corrected (sourceSlots n r)) := by
  apply List.ext_getElem
  · simp [rowWord,rowPrefix,bits]
  · intro i hi _ 
    have in_ : i<2*n := by simpa [rowWord,rowPrefix] using hi
    simp only [rowWord,rowPrefix,List.getElem_map,List.getElem_range,bits,List.getElem_ofFn,lane]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (local_slot_member n r (⟨i,in_⟩ : Fin (2*n))).symm

theorem clause_count (x : ℕ×Rows) : (bare x).rows.length=x.2.length := by
  simp [bare,rowsMask]

theorem logical_semantics (x : ℕ×Rows) :
    relabelRows (bare x).rows=logicalForm x.1 x.2 := by
  simpa [bare,rowsMask,logicalForm,List.map_map,Function.comp_def] using
    Polarity.formula_semantics (x.2.map (sourceSlots x.1))

private theorem slot_width (n : ℕ) (r : EncodedRow) :
    (sourceSlots n r).card≤r.length := by
  classical
  have h : (sourceSlots n r).image Fin.val⊆r.toFinset := by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  have r₀:=Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Fin.val_injective] at r₀
  exact r₀.trans (List.toFinset_card_le r)

theorem width_semantics (k : ℕ) (x : ℕ×Rows) (h : ∀ r∈x.2,r.length≤k) :
    widthAtMost (relabelRows (bare x).rows) k := by
  apply (CanonicalStreamExact.relabel_wide_iff _).mpr
  intro C hc
  obtain ⟨r,rp,rfl⟩:=List.mem_map.mp hc
  unfold Polarity.corrected
  rw [Finset.card_map]
  exact (slot_width _ _).trans (h _ rp)

private theorem serial_sem (n : ℕ) (r : Rows) :
    serial (r.map (rowWord n))=records (rowsMask n r) := by
  induction r with
  | nil=>rfl
  | cons u us ih =>
    change SharpUpper.Canonical.pair (rowWord n u) [] ++ serial (us.map (rowWord n)) =
      pair (bits (Polarity.corrected (sourceSlots n u))) (records (rowsMask n us))
    rw [word_sem,ih]
    let b := bits (Polarity.corrected (sourceSlots n u))
    let t := records (rowsMask n us)
    change (Fields.unary b.length++(b++[]))++t=Fields.unary b.length++(b++t)
    simp only [List.append_nil,List.append_assoc]

private theorem computes_row_with_ctx :
    Computes (fun x:Word×EncodedRow=>pair x.1 (rowPayload x.2))
      (fun x=>rowWord x.1.length x.2) := by
  let src := fun x:Word×EncodedRow=>pair x.1 (rowPayload x.2)
  have ctx : Prints src Prod.fst := fst_ _ _
  have row : Prints src (fun x=>rowPayload x.2) := snd_ _ _
  have count := ctx.length_
  have two : Prints src (fun x=>tally (2*x.1.length)) := by
    apply (count.append count).congr
    intro x
    simp [tally,Nat.two_mul]
  exact (two.both row).computes.then_ (computes_mask.reindex (fun x:Word×EncodedRow=>(2*x.1.length,x.2)))

/-- Real canonical raw byte parser to bare width-(2n) mask rows.
Preserves declared variables and source row order/count, even for empty
source and empty rows. Repeated literals intentionally collapse as in
CNF clause semantics; this is not a bitwise inverse of the serializer. -/
theorem actual_computes :
    Computes (fun x:ℕ×Rows=>source x.1 x.2) (fun x=>(bare x).input) := by
  let src := fun x:ℕ×Rows=>source x.1 x.2
  have body_ : Prints src (fun x=>body x.2) := SharpUpper.Canonical.prints_declared_and_body.second
  have n : Prints src (fun x=>tally x.1) := SharpUpper.Canonical.prints_declared_count
  let f := fun x:ℕ×Rows => (tally x.1,x.2)
  have scan := (computes_context_map ([]:EncodedRow) (encodeList unary)
    (fun ctx row=>rowWord ctx.length row) computes_row_with_ctx).reindex f
  have prep := (n.both body_).computes
  have rewrite_ : Computes src (fun x=>records ((bare x).rows)) := by
    apply (prep.then_ scan).congr
    intro x
    change serial (x.2.map (rowWord (tally x.1).length))=records (rowsMask x.1 x.2)
    simp only [tally,List.length_replicate]
    exact serial_sem x.1 x.2
  exact n.computes.both rewrite_

theorem actual_poly :
    Nonempty (PolyRoutine (ℕ×Rows) (fun x=>source x.1 x.2) (fun x=>(bare x).input)) := by
  obtain ⟨D,o,P,p,go⟩:=actual_computes
  refine ⟨⟨⟨D,o⟩,.times (.constant P) (.power .len p),?_⟩⟩
  intro x
  obtain ⟨t,ht,result⟩:=go x
  exact ⟨t,ht,_,le_rfl,result⟩

#print axioms actual_poly
#print axioms width_semantics
#print axioms logical_semantics
#print axioms clause_count
end ETHSharpOuter.SparseDfs.Flower.CanonicalIngress



end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower

theorem sharp_walk_quotient {n : ℕ} (hn : 2≤n) :
    ((n / ETHSharpOuter.quota (optimalScale n) : ℕ) : ℝ)≤
      (n:ℝ)/Real.sqrt (Real.logb 2 (n:ℝ)) := by
  let q:=ETHSharpOuter.quota (optimalScale n)
  let L:=Real.logb 2 (n:ℝ)
  have hp : (0:ℝ)<q := by exact_mod_cast ETHSharpOuter.quota_pos (optimalScale n)
  have hn' : (1:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) hn)
  have hL : 0<L := Real.logb_pos (by norm_num) hn'
  have hCeil : (optimalScale n : ℝ) = (⌈L⌉₊ : ℝ) := by
    exact congrArg (fun z : ℕ => (z:ℝ)) (Real.natCeil_logb_natCast 2 n).symm
  have hscale : L≤(optimalScale n : ℝ) := by rw [hCeil]; exact Nat.le_ceil L
  have sq : optimalScale n<q^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have square : (optimalScale n : ℝ)≤(q:ℝ)^2 := by exact_mod_cast sq.le
  have s : Real.sqrt L≤(q:ℝ) := by
    calc
      _ ≤ Real.sqrt ((q:ℝ)^2) := Real.sqrt_le_sqrt (hscale.trans square)
      _ = _ := Real.sqrt_sq hp.le
  have div : ((n/q:ℕ):ℝ)≤(n:ℝ)/(q:ℝ) := by
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast Nat.div_mul_le_self n q
  exact div.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hL) s)

def fuelConstant (k : ℕ) : ℕ :=
  4*k*(3*(2:ℕ)^(ETHSharpOuter.ThinSparse.safetyExponent k+2))^k

theorem fuel_poly (k : ℕ) (x : BareRaw) :
    x.fuel k≤fuelConstant k*(x.vars+1)^(2*k+1) := by
  have cap : ETHSharpOuter.sourceScale x.vars≤x.vars := by
    unfold ETHSharpOuter.sourceScale
    exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.lt_two_pow_self (n:=x.vars)).le
  have base := (ETHSharpOuter.source_depth_bound k x.vars).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) (2*k)))
  unfold BareRaw.fuel
  rw [pow_succ,←Nat.mul_assoc]
  exact Nat.mul_le_mul base (Nat.le_succ _)

/-- Quantitative sharp scheduler visit envelope, separate from the cost of
any canonical count callback. The polynomial factor is explicitly fixed
by k. No extra loglog n enters the sparse traversal exponent. -/
theorem sharp_walk_cap (k : ℕ) (x : BareRaw) (hn : 2≤x.vars) :
    (walkCap k x : ℝ)≤4*((fuelConstant k:ℝ)+1)*((x.vars:ℝ)+1)^(2*k+1)*
      (2:ℝ)^((x.vars:ℝ)/Real.sqrt (Real.logb 2 (x.vars:ℝ))) := by
  let q:=ETHSharpOuter.quota (optimalScale x.vars)
  have hf := fuel_poly k x
  have hpos : 1≤(x.vars+1)^(2*k+1) := Nat.pow_pos (Nat.zero_lt_succ _)
  have hbase : x.fuel k+1≤(fuelConstant k+1)*(x.vars+1)^(2*k+1) := by
    calc
      _ ≤ fuelConstant k*(x.vars+1)^(2*k+1)+(x.vars+1)^(2*k+1) := Nat.add_le_add hf hpos
      _ = _ := by ring
  have hp : (2:ℝ)^((x.vars/q:ℕ):ℝ)≤
      (2:ℝ)^((x.vars:ℝ)/Real.sqrt (Real.logb 2 (x.vars:ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (sharp_walk_quotient hn)
  unfold walkCap
  push_cast
  rw [←Real.rpow_natCast (2:ℝ) (x.vars/q)]
  have hbaseR : (x.fuel k:ℝ)+1≤((fuelConstant k:ℝ)+1)*((x.vars:ℝ)+1)^(2*k+1) := by
    exact_mod_cast hbase
  have c₄ := mul_le_mul_of_nonneg_left hbaseR (by norm_num : (0:ℝ)≤4)
  exact mul_le_mul (by simpa only [mul_assoc] using c₄) hp (by positivity) (by positivity)

#print axioms sharp_walk_quotient
#print axioms fuel_poly
#print axioms sharp_walk_cap
end ETHSharpOuter.SparseDfs.Flower


end



set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalIngress
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)
open SharpUpper.Canonical (Rows source)

/-- Pure legal-source domain, not an additional argument supplied on tape. -/
def SourceDomain (k : ℕ) :=
  {x : ℕ×Rows // ∀ r∈x.2,r.length≤k ∧ ∀ c∈r,c<2*x.1}

def sourceInput {k : ℕ} (x : SourceDomain k) : Word :=
  source x.val.1 x.val.2

def sourceCount {k : ℕ} (x : SourceDomain k) : Word :=
  mask (x.val.1+1) (weight (logicalForm x.val.1 x.val.2) (fun _=>(1:ℕ)))

set_option maxHeartbeats 1700000 in
/-- The conditional outer solver accepts the exact canonical-source ABI
used by the density dispatcher, not a separately supplied mask or layout.
The physical canonical parser is charged at both time and peak workspace.
Row count is unchanged, so the raw density test and threshold can be
shared without reinterpretation of m. -/
theorem sharp_outer_source (k : ℕ) (hk : 2≤k)
    (D : Decider) (d : Fin D.k) (DT DW : ℕ→ℕ)
    (law : LeafRenderer.senderLeafLaw k D d DT DW) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ P : ResourcePoly,
      ∀ x : SourceDomain k,
        let S:=(sourceInput x).length+1
        ∃ t≤P.eval S+walkCap k (bare x.val)*(P.eval S+28*DT x.val.1),
          FileCall.Returns M o (Fields.word (sourceInput x)) (Fields.word (sourceCount x))
            t (P.eval S+28*DW x.val.1) := by
  obtain ⟨I⟩:=actual_poly
  obtain ⟨Z,z,R,run_⟩:=sharp_outer_from_canonical k hk D d DT DW law
  let K:= ResourcePoly.comp (.plus .len I.cap) R
  let P:= ResourcePoly.plus (.plus I.cap (.constant 1)) K
  refine ⟨call I.program.device I.program.out Z,slot I.program.out z,P,?_⟩
  intro x
  let S:=(sourceInput x).length+1
  let y : BoundedRaw k := ⟨bare x.val,width_semantics k x.val (fun r hr=>(x.prop r hr).1)⟩
  obtain ⟨t,ht,V,hv,start⟩:=I.runs x.val
  obtain ⟨u,hu,done_⟩:=run_ y
  have hw : y.val.input.length+1≤S+I.cap.eval S := by
    have r := returned_length start
    have tbound : t≤I.cap.eval S := ht
    change y.val.input.length≤(sourceInput x).length+t at r
    calc
      _ ≤ (sourceInput x).length+t+1 := Nat.add_le_add_right r 1
      _ = S+t := by unfold S;omega
      _ ≤ _ := Nat.add_le_add_left tbound _
  have RK : R.eval (y.val.input.length+1)≤K.eval S := by
    change _≤(ResourcePoly.comp (.plus .len I.cap) R).eval S
    rw [ResourcePoly.eval_comp]
    exact R.mono hw
  have RP : R.eval (y.val.input.length+1)≤P.eval S :=
    RK.trans (by change K.eval S≤(I.cap.eval S+1)+K.eval S;omega)
  have hCount : exactCount y.val=sourceCount x := by
    unfold exactCount sourceCount y
    change mask (x.val.1+1) (weight (relabelRows (bare x.val).rows) (fun _=>(1:ℕ)))=_
    rw [logical_semantics]
    rfl
  obtain ⟨w,hwc,last⟩:=FileCall.executed I.program.device I.program.out Z z _ _
    (Fields.word (exactCount y.val)) t u V _ start done_
  have sum_le : t+1+R.eval (y.val.input.length+1)≤P.eval S :=
    Nat.add_le_add (Nat.add_le_add_right ht 1) RK
  refine ⟨w,?_,?_⟩
  · change w≤t+1+u at hwc
    calc
      _ ≤ t+1+u := hwc
      _ ≤ t+1+(R.eval (y.val.input.length+1)+walkCap k y.val*
            (R.eval (y.val.input.length+1)+28*DT x.val.1)) :=
        Nat.add_le_add_left hu _
      _ = (t+1+R.eval (y.val.input.length+1))+
          walkCap k y.val*(R.eval (y.val.input.length+1)+28*DT x.val.1) := by ring
      _ ≤ _ := Nat.add_le_add sum_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right RP _))
  · rw [←hCount]
    apply space_mono last
    refine max_le ?_ (Nat.add_le_add_right RP _)
    have hv' : V≤I.cap.eval S := hv
    have fit : V≤P.eval S := hv'.trans (by change I.cap.eval S≤(I.cap.eval S+1)+K.eval S;omega)
    exact fit.trans (Nat.le_add_right _ _)

#print axioms sharp_outer_source
end ETHSharpOuter.SparseDfs.Flower.CanonicalIngress

end

