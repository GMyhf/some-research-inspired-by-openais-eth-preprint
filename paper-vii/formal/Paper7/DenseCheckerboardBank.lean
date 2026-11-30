import Paper7.DenseGridActiveRoot
import Paper7.DenseIndexedBank
import Paper7.DenseCreationOwnership

/-! Name the original numerical tables of the two checkerboard colours
on the actual numbered binary incidence file, preserving each port bit.
The input table contains one full native word at every local assignment. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed
open DenseMarginalFile DenseCreation NativeDfsControl NativeDfsControl.Files MainUniform
open FinitePrecision ProductContraction DenseBinarySource
open scoped BigOperators Classical
variable {E V:Type} [Fintype E] [Fintype V] [DecidableEq V] (f:E→V)
def vertex:=Fintype.equivFin V
def edge:=Fintype.equivFin E
def owner (i:Fin (Fintype.card E)):Fin (Fintype.card V):=vertex (f (edge.symm i))
def ports (v:Fin (Fintype.card V)):Ports (owner f) v≃Ports f (vertex.symm v):=
  Equiv.subtypeEquiv edge.symm (fun j=>by change vertex _=v ↔ _;exact vertex.apply_eq_iff_eq_symm_apply)
def order (v:Fin (Fintype.card V)):=Fintype.equivFin (Ports (owner f) v)
def count (v:Fin (Fintype.card V)):=Fintype.card (Ports (owner f) v)
def ordinals:Fin (Fintype.card E)≃(v:Fin (Fintype.card V))×Fin (count f v):=
  (Equiv.sigmaFiberEquiv (owner f)).symm.trans (Equiv.sigmaCongrRight (order f))
variable {p:ℕ} (T:Raw f Bool→Word p)
def entry (v:Fin (Fintype.card V)) (x:Fin (count f v)→Fin 2):ℤ:=
  (T ⟨vertex.symm v,fun j=>SideInput.bit.symm (x (order f v ((ports f v).symm j)))⟩).val
def side:Side (Fintype.card E) 2 p:=⟨Fintype.card V,count f,ordinals f,entry f T⟩
omit [DecidableEq V] in
theorem port_owner (e:Fin (Fintype.card E)):(side f T).owner e=owner f e:=rfl
def input (b:ℕ) (hp:0<p):SideInput:=⟨Fintype.card E,p,b,hp,side f T⟩
omit [DecidableEq V] in
theorem native (b:ℕ) (hp:0<p) (v:Fin (Fintype.card V)) (x:Ports (owner f) v→Bool):
    (input f T b hp).tables (Equiv.refl _) v x=T ⟨vertex.symm v,fun j=>x ((ports f v).symm j)⟩:=by
  change (((T ⟨vertex.symm v,fun j=>_⟩).val:ℤ):Word p)=_
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  apply congrArg T;apply congrArg (Sigma.mk _);funext j
  let i:=(ports f v).symm j
  change SideInput.bit.symm (((side f T).rows v ((input f T b hp).colorings (Equiv.refl _) v x)) (order f v i))=x i
  have eq_:(side f T).coord v i=order f v i:=by rcases i with ⟨e,he⟩;cases he;rfl
  rw [←eq_]
  have row_ (h:Ports (side f T).owner v→Fin 2):(side f T).rows v h ((side f T).coord v i)=h i:=
    congrArg h (((side f T).coord v).symm_apply_apply i)
  rw [row_];change SideInput.bit.symm (SideInput.bit (x i))=x i;exact SideInput.bit.symm_apply_apply _
theorem arity (v:Fin (Fintype.card V)):count f v=Fintype.card (Ports f (vertex.symm v)):=
  Fintype.card_congr (ports f v)
omit [DecidableEq V] in
theorem source_word (q:ℕ) (hp:0<p) (v:Fin (Fintype.card V)) (j:Fin (2^count f v)):
    let u:=input f T q hp;let row:=u.raw.table v
    (row.bank.drop (j.val*p)).take p=scalar p (entry f T v (finFunctionFinEquiv.symm j)):=by
  exact DenseIndexed.bank_word ((input f T q hp).raw.table v) j
theorem serialized {k:ℕ} (A:Fin k→Files.Word) (i:Fin k):(A i).length≤(Records.serial (List.ofFn A)).length:=by
  have mem_:Records.box (A i)∈(List.ofFn A).map Records.box:=List.mem_map.mpr ⟨A i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
  have le:=List.Sublist.length_le (List.sublist_flatten_of_mem mem_)
  rw [Records.box_bound] at le
  exact (by omega : (A i).length≤2*(A i).length+1).trans le
omit [DecidableEq V] in
theorem contains_words (b:ℕ) (hp:0<p) (v:Fin (Fintype.card V)):
    2^count f v*p≤((input f T b hp).raw.file).length:=by
  let u:=input f T b hp
  let q:=u.raw.table v
  have len:q.bank.length=2^count f v*p:=Words.size _ _ _
  have full:=serialized (fun v=> (u.raw.table v).file) v
  have first:q.bank.length≤q.file.length:=by unfold Source.file;simp only [NativeDfsLeaf.Product.pair_size];omega
  have last_:(Records.serial (List.ofFn (fun v=>(u.raw.table v).file))).length≤u.raw.file.length:=by
    change (Records.serial (List.ofFn (fun v=>(u.raw.table v).file))).length≤(pair _ (pair _ (Records.serial (List.ofFn (fun v=>(u.raw.table v).file))))).length
    simp only [NativeDfsLeaf.Product.pair_size];omega
  exact len ▸ first.trans (full.trans last_)
end Paper7.DenseGridPrice.Indexed
#print axioms Paper7.DenseGridPrice.Indexed.native
#print axioms Paper7.DenseGridPrice.Indexed.contains_words
