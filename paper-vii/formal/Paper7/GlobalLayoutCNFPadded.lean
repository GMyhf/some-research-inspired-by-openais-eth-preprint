import Paper7.GlobalLayoutCNFPortNames
import Paper7.NativeValueCNFPaddingFile

/-! Fixed padding is genuinely printed. Each fresh name has one separate
positive singleton and the old variables keep their original declared
numbers. The compact header and every literal pointer use the new width. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFPadded
open DefinitionalCNF NativeDfsControl NativeDfsControl.Files NativeValueOracle NativePublicNumbers
open CNFPorts PermissionIndexedFile PermissionExposedInputFile PermissionExposedPositiveSerializer
open PermissionExposedNamedFile PermissionDiagonalOrder
attribute [local irreducible] Prints Computes

def W (p:Form) (k:ℕ):ℕ:=width (p.val.n+k) (p.val.m+k)
theorem room (p:Form) (k:ℕ):p.val.n+k+(p.val.m+k)<2^(W p k):=Nat.lt_of_succ_le (Nat.le_pow_clog (by decide:1<2) _)
theorem widthFile (k:ℕ):Prints source (fun p=>tally (W p k)):=by
  let a:=fun p:Form=>p.val.n+k+(p.val.m+k)
  have N:=names.tallyAdd (constant source (tally k))
  have M:Prints source (fun p:Form=>tally (p.val.m+k)):=(CNFPad.count_file.reindex Subtype.val).tallyAdd (constant source (tally k))
  exact logarithm_from source (fun p=>a p+1) (fun _=>Nat.succ_pos _) (N.tallyAdd M).successor

theorem rowFile_ (k:ℕ):Prints rowFile (fun r=>PermissionExposedInputFile.row (W r.1 k) r.1.val.F[r.2]):=by
  let l:=fun (r:Row) (j:Fin (row r).length)=>ptr (W r.1 k) (lit ⟨r,j⟩).value
  have w:Prints litFile (fun i=>tally (W i.1.1 k)):=(copy litFile).first.first.then_ ((widthFile k).reindex (fun i:Lit=>i.1.1))
  have one:Prints litFile (fun i=>l i.1 i.2):=sign.append (binaryId _ _ _ w CNFPorts.owner (fun i:Lit=>by
    change (lit i).value.1.val<2^W i.1.1 k
    have hn:(lit i).value.1.val < i.1.1.val.n:=(lit i).value.1.isLt;have h:=room i.1.1 k;omega))
  have sz:=CNFPad.arity_file.reindex row
  apply (sz.append ((constant rowFile [false]).append (ChoiceGrid.collect rowFile _ l sz one))).congr
  intro r;change _=List.replicate _ true++[false]++literals _ _
  rw [lits_eq,←List.append_assoc]
  exact congrArg (fun ys=>tally (row r).length++[false]++ys) (CNFPad.from_list r.1.val.F[r.2] (ptr (W r.1 k)))

theorem oldFile (k:ℕ):Prints source (fun p=>clauses (W p k) p.val.F):=by
  apply (ChoiceGrid.collect source (fun p:Form=>p.val.m) (fun p j=>PermissionExposedInputFile.row (W p k) p.val.F[j])
    (CNFPad.count_file.reindex Subtype.val) (rowFile_ k)).congr
  intro p;rw [rows_eq];exact CNFPad.from_list _ _

theorem newFile (k:ℕ):Prints source (fun p=>clauses (W p k) (tail_ p.val.n k)):=by
  let s:=fun i:Σ_:Form,Fin k=>pair (source i.1) (tally i.2.val)
  have n:Prints s (fun i=>tally i.1.val.n):=(copy s).first.then_ (names.reindex Sigma.fst)
  have w:Prints s (fun i=>tally (W i.1 k)):=(copy s).first.then_ ((widthFile k).reindex Sigma.fst)
  have one:Prints s (fun i=>block (W i.1 k) (i.1.val.n+i.2.val)):=
    (constant s [true,false,true]).append (binaryId _ _ _ w (n.tallyAdd (copy s).second) (fun i=>by have:=room i.1 k;have:=i.2.isLt;omega))
  apply (ChoiceGrid.collect source (fun _:Form=>k) (fun p i=>block (W p k) (p.val.n+i.val)) (constant source (tally k)) one).congr
  intro p;rw [bytes];change _=(List.range k).flatMap _;rw [←List.map_coe_finRange,List.flatMap_map]

theorem written (k:ℕ):Prints source (fun p=>write (padded p.val.F k)):=by
  have n:=names.tallyAdd (constant source (tally k))
  have m:Prints source (fun p:Form=>tally (p.val.m+k)):=(CNFPad.count_file.reindex Subtype.val).tallyAdd (constant source (tally k))
  have w:=widthFile k
  have nword:=binaryId _ _ _ w n (fun p=>by have:=room p k;omega)
  have mword:=binaryId _ _ _ w m (fun p=>by have:=room p k;omega)
  have header_:=(((w.append (constant source [false])).append nword).append mword)
  apply (header_.append ((oldFile k).append (newFile k))).congr
  intro p;rw [write,(size p.val.F k).1,PermissionExposedOrderedBytes.pad_bytes];rfl

theorem narrow (p:Form) (k:ℕ):∀c∈padded p.val.F k,c.length≤3:=by
  intro c hc;rcases List.mem_append.mp hc with old|new_
  · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp old;simpa only [List.length_map] using p.val.three x hx
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp new_;exact (by decide:1≤3)

def form (p:Form) (k:ℕ):Form:=⟨⟨p.val.n+k,padded p.val.F k,narrow p k⟩,by
  have size_:=(size p.val.F k)
  have old:p.val.n≤(write p.val.F).length:=p.property
  change p.val.n+k≤(write (padded p.val.F k)).length
  rw [PermissionIndexedFile.length] at old ⊢
  rw [size_.1,size_.2]
  have mono:width p.val.n p.val.F.length≤width (p.val.n+k) (p.val.F.length+k):=Nat.clog_mono_right _ (by omega)
  have m:OrdinaryPermissions.lengthSum p.val.F*(width p.val.n p.val.F.length+2)≤
      (OrdinaryPermissions.lengthSum p.val.F+k)*(width (p.val.n+k) (p.val.F.length+k)+2):=Nat.mul_le_mul (by omega) (by omega)
  omega⟩
end Paper7.GlobalLayout.CNFPadded
#print axioms Paper7.GlobalLayout.CNFPadded.written
#print axioms Paper7.GlobalLayout.CNFPadded.form
