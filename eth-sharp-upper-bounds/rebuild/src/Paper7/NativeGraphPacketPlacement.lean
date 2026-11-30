import Paper7.AlgebraSourceSeating
import Paper7.NativePhysicalGraphBytes
import Mathlib.Algebra.Order.Floor.Div

/-! The Appendix D orientation rule implemented on ordered pairs of
labels. A real edge's rank in its original class determines the slot
and copy. Turning that pair at its slot gives its actual packet; the
same turn reads the original labels back at both ends. -/
namespace Paper7.NativePhysicalSlots.Packing
open SourceSeats
variable {a E:ℕ}

abbrev Label (a:ℕ):=SourceSeats.Word a 64
abbrev Class (a:ℕ):=Cell a 64
abbrev W (a:ℕ):=64^a
abbrev classes (a:ℕ):=W a*W a

def number (a:ℕ):Class a≃Fin (classes a):=
  (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv).trans finProdFinEquiv

def classMask (tag:Fin E→Class a) (c:Class a) (e:Fin E):Bool:=decide (tag e=c)
def load (tag:Fin E→Class a) (c:Class a):ℕ:=(slots (classMask tag c)).length
def peak (tag:Fin E→Class a):ℕ:=Finset.univ.sup (fun i:Fin (classes a)=>load tag ((number a).symm i))
def copies (tag:Fin E→Class a):ℕ:=peak tag ⌈/⌉ 2^a
def packets (tag:Fin E→Class a):ℕ:=classes a*copies tag
def rank (tag:Fin E→Class a) (e:Fin E):Fin (load tag (tag e)):=ordinal _ e (by simp [classMask])
theorem rank_at (tag:Fin E→Class a) (e:Fin E):physical (classMask tag (tag e)) (rank tag e)=e:=occupied_ordinal .. 

theorem fits (tag:Fin E→Class a) (c:Class a):load tag c≤copies tag*2^a:=by
  have lo:load tag ((number a).symm ((number a) c))≤peak tag:=Finset.le_sup (f:=fun i=>load tag ((number a).symm i)) (Finset.mem_univ _)
  rw [Equiv.symm_apply_apply] at lo
  exact lo.trans (by rw [Nat.mul_comm];exact (ceilDiv_le_iff_le_mul (by positivity:0<(2:ℕ)^a)).mp (le_rfl:(peak tag ⌈/⌉ 2^a)≤_))

def slot (tag:Fin E→Class a) (e:Fin E):Slot a:=⟨(rank tag e).val%2^a,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
def copy (tag:Fin E→Class a) (e:Fin E):Fin (copies tag):=
  ⟨(rank tag e).val/2^a,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ((rank tag e).isLt.trans_le (fits ..))⟩
def name (tag:Fin E→Class a) (base:Class a) (c:Fin (copies tag)):Fin (packets tag):=
  finProdFinEquiv (number a base,c)
def unname (tag:Fin E→Class a) (p:Fin (packets tag)):Class a×Fin (copies tag):=
  let v:Fin (classes a)×Fin (copies tag):=finProdFinEquiv.symm p
  ((number a).symm v.1,v.2)
theorem named (tag:Fin E→Class a) (c:Class a) (i:Fin (copies tag)):unname tag (name tag c i)=(c,i):=by
  simp only [unname,name,Equiv.symm_apply_apply]
def placement (tag:Fin E→Class a):Locations a (packets tag) E:=fun e=>
  (name tag (turn (slot tag e) (tag e)) (copy tag e),slot tag e)

theorem original (tag:Fin E→Class a) (e:Fin E):
    turn (placement tag e).2 (unname tag (placement tag e).1).1=tag e ∧
      (unname tag (placement tag e).1).2.val*2^a+(placement tag e).2.val=(rank tag e).val:=by
  simp only [placement,named,turn_turn,true_and]
  exact Nat.div_add_mod' _ _

theorem unique (tag:Fin E→Class a):Function.Injective (placement tag):=by
  intro i j pos
  obtain ⟨ci,ri⟩:=original tag i;obtain ⟨cj,rj⟩:=original tag j
  rw [pos] at ci ri
  have c:tag i=tag j:=ci.symm.trans cj
  have rank_:(rank tag i).val=(rank tag j).val:=ri.symm.trans rj
  let f:=classMask tag (tag j)
  have mem:f i=true:=by simp [f,classMask,c]
  have ord:(ordinal f i mem).val=(rank tag i).val:=by
    change (slots (classMask tag (tag j))).idxOf i=(slots (classMask tag (tag i))).idxOf i;rw [c]
  have h:ordinal f i mem=rank tag j:=Fin.ext (ord.trans rank_)
  exact (occupied_ordinal f i mem).symm.trans ((congrArg (physical f) h).trans (rank_at tag j))

def labels (tag:Fin E→Class a):Pairs a (packets tag):=fun p b=>if b then (unname tag p).1.1 else (unname tag p).1.2

theorem port_labels (tag:Fin E→Class a) (e:Fin E) (d:Fin a):
    rowTag (symbols (labels tag) d) d.val (placement tag e).1 (placement tag e).2=(tag e).1 d ∧
    colTag (symbols (labels tag) d) d.val (placement tag e).1 (placement tag e).2=(tag e).2 d:=by
  have u:=(original tag e).1
  have ht:=congrArg (fun c:Class a=>(c.1 d,c.2 d)) u
  rw [Prod.ext_iff] at ht
  simp only [rowTag,colTag,symbols,labels,turn] at ht ⊢
  cases h:ModeLabels.digit d.val (placement tag e).2.val <;>simpa [h] using ht

end Paper7.NativePhysicalSlots.Packing
#print axioms Paper7.NativePhysicalSlots.Packing.unique
#print axioms Paper7.NativePhysicalSlots.Packing.port_labels
