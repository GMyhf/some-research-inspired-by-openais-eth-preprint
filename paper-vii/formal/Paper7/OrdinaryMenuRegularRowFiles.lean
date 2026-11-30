import Paper7.OrdinaryMenuRegularRows
import Paper7.MainUniformSumDispatch

/-! Print each actual owner cell of the enlarged positive exact-one instance using its original one-hot representation and no table oracle. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RegularRows
open DegreeThreeHamiltonian NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open MainUniform.SumDispatch PermissionBridgeOrdinary
open scoped Classical

private theorem field_bit (T:ExactTable n m) (q:ℕ) (hm:0<m) (hn:0<n) (c:Fin (m+q)) (j:Fin 3) (v:Fin (n+2*q)):
    decide ((pad T q).owner c j=v)=
      (if c.val<m then if v.val<2*q then false else
        decide (T.owner ⟨c.val%m,Nat.mod_lt _ hm⟩ j=⟨(v.val-2*q)%n,Nat.mod_lt _ hn⟩)
       else if j.val=0 then decide (v.val=2*(q-1-(c.val-m))+1) else decide (v.val=2*(q-1-(c.val-m)))):=by
  by_cases hc:c.val<m
  · rw [if_pos hc]
    change decide ((if h:c.val<m then _ else _)=v)=_
    rw [dif_pos hc]
    by_cases hv:v.val<2*q
    · rw [if_pos hv];apply decide_eq_false;intro e
      have h:=congrArg Fin.val e;change 2*q+_ = v.val at h;omega
    · rw [if_neg hv];apply decide_eq_decide.mpr
      rw [Fin.ext_iff,Fin.ext_iff];dsimp only [oldVar]
      have cr:(⟨c.val%m,Nat.mod_lt _ hm⟩:Fin m)=⟨c.val,hc⟩:=Fin.ext (Nat.mod_eq_of_lt hc)
      rw [cr,Nat.mod_eq_of_lt (show v.val-2*q<n by have:=v.isLt;omega)];omega
  · rw [if_neg hc];change decide ((if h:c.val<m then _ else _)=v)=_;rw [dif_neg hc]
    by_cases h:j.val=0
    · rw [if_pos h];apply decide_eq_decide.mpr;rw [Fin.ext_iff]
      change 2*(q-1-(c.val-m))+(decide (j.val=0)).toNat=v.val ↔ _
      rw [decide_eq_true h];exact eq_comm
    · rw [if_neg h];apply decide_eq_decide.mpr;rw [Fin.ext_iff]
      change 2*(q-1-(c.val-m))+(decide (j.val=0)).toNat=v.val ↔ _
      rw [decide_eq_false h];exact eq_comm

variable {α:Type} {s:α→Word} {dim rows:α→ℕ} (T:∀x,ExactTable (dim x) (rows x))

theorem print_table (q:α→ℕ) (paid:N s q) (pos:∀x,0<rows x) (original:Computes s (fun x=>(T x).raw)):
    Computes s (fun x=>(pad (T x) (q x)).raw):=by
  let vars:=fun x=>dim x+2*q x
  let lines:=fun x=>rows x+q x
  let extent:=fun x=>lines x*3*vars x
  let src:=key s (n:=extent)
  let idx:=fun z:Item extent=>finProdFinEquiv.symm z.2
  let pair_:=fun z:Item extent=>finProdFinEquiv.symm (idx z).1
  let c:=fun z:Item extent=>(pair_ z).1
  let j:=fun z:Item extent=>(pair_ z).2
  let v:=fun z:Item extent=>(idx z).2
  have dimpos (x:α):0<dim x:=Nat.zero_lt_of_lt ((T x).owner ⟨0,pos x⟩ 0).isLt
  have bigpos (z:Item extent):0<vars z.1:=(dimpos z.1).trans_le (Nat.le_add_right _ _)
  have variableCount:N s vars:=plus original.first (mul (const s 2) paid)
  have rowCount:N s lines:=plus original.second.first paid
  have baseFile:Computes src (s∘Sigma.fst):=SumDispatch.source s extent
  have old:Computes src (fun z:Item extent=>(T z.1).raw):=baseFile.then_ (original.reindex Sigma.fst)
  have groups:N src (q∘Sigma.fst):=baseFile.then_ (paid.reindex Sigma.fst)
  have allVars:=baseFile.then_ (variableCount.reindex Sigma.fst)
  have order:N src (fun z:Item extent=>z.2.val):=ordinal s extent
  have rowSlot:N src (fun z=>(idx z).1.val):=quot order allVars bigpos
  have slot:N src (fun z=>(j z).val):=rem_ rowSlot (const src 3) (fun _=>by decide)
  have row:N src (fun z=>(c z).val):=quot rowSlot (const src 3) (fun _=>by decide)
  have col:N src (fun z=>(v z).val):=rem_ order allVars bigpos
  let oldLine:=fun z:Item extent=>(⟨(c z).val%rows z.1,Nat.mod_lt _ (pos z.1)⟩:Fin (rows z.1))
  let oldCol:=fun z:Item extent=>(⟨((v z).val-2*q z.1)%dim z.1,Nat.mod_lt _ (dimpos z.1)⟩:Fin (dim z.1))
  have origin:=mul (const src 2) groups
  have lookup:=ExactTable.reads_owner (fun z:Item extent=>T z.1) old oldLine j oldCol
    (rem_ row old.second.first (fun z=>pos z.1)) slot (rem_ (minus col origin) old.first (fun z=>dimpos z.1))
  have oldPart:=Loops.choose (lt_ col origin) (constant src [false]).computes lookup
  have tail:=mul (const src 2) (minus (minus groups (const src 1)) (minus row old.second.first))
  have newPart:=Loops.choose (equals slot (const src 0)) (equals col (plus tail (const src 1))) (equals col tail)
  have put:=Loops.choose (lt_ row old.second.first) oldPart newPart
  apply variableCount.both (rowCount.both (table_write s extent (fun x=>(pad (T x) (q x)).cells)
    (mul (mul rowCount (const s 3)) variableCount) (put.congr ?_)))
  intro z
  change (if decide ((c z).val<rows z.1) then _ else _)=_ 
  have value:=field_bit (T z.1) (q z.1) (pos z.1) (dimpos z.1) (c z) (j z) (v z)
  change _=[decide ((pad (T z.1) (q z.1)).owner (c z) (j z)=v z)];rw [value]
  dsimp only [Function.comp_apply]
  by_cases h:(c z).val<rows z.1 <;>by_cases k:(v z).val<2*q z.1 <;>by_cases u:(j z).val=0 <;>
    simp [h,k,u,oldLine,oldCol]

#print axioms print_table
end Paper7.OrdinaryMenuDiagonal.RegularRows
