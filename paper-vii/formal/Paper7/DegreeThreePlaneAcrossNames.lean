import Paper7.DegreeThreePlaneDeckNames

/-! Four consecutive rails per prior crossing. Their exact increasing
numeric index recovers both the selected old occurrence and the rail
number, even when the crossing list is empty. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross
open scoped Classical
namespace Four
variable {A B:Type}
def flat (xs:List A) (f:A→Fin 4→B):List B:=xs.flatMap (fun j=>List.ofFn (f j))
theorem len (xs:List A) (f:A→Fin 4→B):(flat xs f).length=4*xs.length:=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>unfold flat at ih ⊢;simp only [List.flatMap_cons,List.length_append,List.length_ofFn,List.length_cons,ih];omega

def index (xs:List A) (f:A→Fin 4→B) (j:Fin xs.length) (r:Fin 4):Fin (flat xs f).length:=
  ⟨4*j.val+r.val,by rw [len];have hi:=j.isLt;have hr:=r.isLt;omega⟩
theorem read (xs:List A) (f:A→Fin 4→B) (j:Fin xs.length) (r:Fin 4):(flat xs f)[(index xs f j r).val]=f xs[j] r:=by
  induction xs with
  | nil=>exact Fin.elim0 j
  | cons x xs ih=>
    refine Fin.cases ?_ (fun z=>?_) j
    · change ((List.ofFn (f x))++flat xs f)[4*0+r.val]' (by rw [List.length_append,List.length_ofFn];have:=r.isLt;omega)=f x r
      rw [List.getElem_append_left (by rw [List.length_ofFn];omega),List.getElem_ofFn];apply congrArg (f x);apply Fin.ext;change 4*0+r.val=r.val;omega
    · change ((List.ofFn (f x))++flat xs f)[4*(z.val+1)+r.val]'(by rw [List.length_append,List.length_ofFn,len];have:=r.isLt;have:=z.isLt;omega)=f xs[z] r
      rw [List.getElem_append_right (by rw [List.length_ofFn];omega)]
      have e:4*(z.val+1)+r.val-(List.ofFn (f x)).length=4*z.val+r.val:=by rw [List.length_ofFn];omega
      have h:=ih z
      simpa only [index,e] using h

def decode (xs:List A) (f:A→Fin 4→B) (i:Fin (flat xs f).length):Fin xs.length×Fin 4:=
  (⟨i.val/4,by have h:=i.isLt;have z:=len xs f;omega⟩,⟨i.val%4,Nat.mod_lt _ (by decide)⟩)
theorem back (xs:List A) (f:A→Fin 4→B) (i:Fin (flat xs f).length):index xs f (decode xs f i).1 (decode xs f i).2=i:=by
  apply Fin.ext;change 4*(i.val/4)+i.val%4=i.val;omega
theorem at_ (xs:List A) (f:A→Fin 4→B) (i:Fin (flat xs f).length):
    (flat xs f)[i]=f xs[(decode xs f i).1] (decode xs f i).2:=by
  have e:=read xs f (decode xs f i).1 (decode xs f i).2;rw [back] at e;exact e
end Four
variable {L:Type} {W:Wired L} {ps:List (Wired.Pair L)} (s:Growing.State W ps)
def cell (j:Fin ps.length) (r:Fin 4):s.net.E×Bool:=(s.tracks (j,r),![false,true,false,true] r)
theorem trueSide (r:Fin 4):![false,true,false,true] r=decide (r.val%2=1):=by fin_cases r <;>rfl

theorem data_index (xs:List (Fin ps.length)) (base:s.net.E) (j:Fin xs.length) (r:Fin 4):
    Frontier.data (Growing.across s xs) base (4*j.val+r.val)=cell s xs[j] r:=by
  let i:=Four.index xs (cell s) j r
  change Frontier.data (Four.flat xs (cell s)) base i.val=_
  rw [Frontier.data_at _ _ _ i.isLt];exact Four.read xs (cell s) j r

theorem data_decode (xs:List (Fin ps.length)) (base:s.net.E) (i:Fin (Growing.across s xs).length):
    Frontier.data (Growing.across s xs) base i.val=cell s xs[(Four.decode xs (cell s) i).1] (Four.decode xs (cell s) i).2:=by
  rw [Frontier.data_at _ _ _ i.isLt];exact Four.at_ xs (cell s) i

theorem track_unique (xs:List (Fin ps.length)) (base:s.net.E) (no:xs.Nodup):
    Function.Injective (fun i:Fin (Growing.across s xs).length=>(Frontier.data (Growing.across s xs) base i.val).1):=by
  intro i j eq
  change (Frontier.data (Growing.across s xs) base i.val).1=(Frontier.data (Growing.across s xs) base j.val).1 at eq
  rw [data_decode s xs base i,data_decode s xs base j] at eq
  have h:=s.tracks.injective eq
  have a:=Prod.mk.inj h
  have inj:=List.nodup_iff_injective_getElem.mp no
  have p:Four.decode xs (cell s) i=Four.decode xs (cell s) j:=Prod.ext (inj a.1) a.2
  exact (Four.back xs (cell s) i).symm.trans ((congrArg (fun v=>Four.index xs (cell s) v.1 v.2) p).trans (Four.back xs (cell s) j))

theorem not_port (xs:List (Fin ps.length)) (base:s.net.E) (e:W.E) (i:ℕ) (cap:i<(Growing.across s xs).length):
    (Frontier.data (Growing.across s xs) base i).1≠s.ports e:=by
  have eq:=data_decode s xs base ⟨i,cap⟩
  change (Frontier.data (Growing.across s xs) base i).1≠s.ports e
  rw [eq];exact (s.separated _ _).symm
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.data_index
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.track_unique
