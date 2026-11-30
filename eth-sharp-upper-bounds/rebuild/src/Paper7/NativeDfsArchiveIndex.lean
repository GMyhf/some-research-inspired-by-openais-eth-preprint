import Paper7.NativeDfsArchiveAppend
import Paper7.NativeDfsLeafOwnerParts
/-! One measured original-depth lookup on the actual append-only
ancestral archive. The remaining original vertex or packet identifier
and the port bits survive the entire physical lookup. -/
noncomputable section
namespace Paper7.NativeDfsControl.Archive
open NativeDfsControl.Files NativeDfsLeaf.OwnerFile FiniteThreshold
open CircuitEncoding.Code

def frames (B n:ℕ) (f:ℕ→List Bool):List (Frame B):=(List.range n).map (fun i=>(digits B i,f i))

theorem no_slot (B n j:ℕ) (f:ℕ→List Bool) (low:n≤j) (fit:j<2^B):read_ (digits B j) (frames B n f)=[]:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have unequal:digits B j≠digits B n:=by
      intro e;have h:=congrArg number e;rw [number_digits _ _ fit,number_digits _ _ (by omega)] at h;omega
    simp only [frames,List.range_succ,List.map_append,List.map_singleton,read_,List.flatMap_append,List.flatMap_singleton]
    change read_ _ (frames B n f)++(if digits B j=digits B n then f n else [])=[]
    rw [ih (by omega),if_neg unequal];rfl

theorem slot (B n j:ℕ) (f:ℕ→List Bool) (live:j<n) (fit:n≤2^B):read_ (digits B j) (frames B n f)=f j:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    simp only [frames,List.range_succ,List.map_append,List.map_singleton,read_,List.flatMap_append,List.flatMap_singleton]
    change read_ _ (frames B n f)++(if digits B j=digits B n then f n else [])=_
    by_cases last:j=n
    · subst j;rw [no_slot _ _ _ _ le_rfl (by omega),if_pos rfl,List.nil_append]
    · have neq:digits B j≠digits B n:=by
        intro e;have num:=congrArg number e;rw [number_digits _ _ (by omega),number_digits _ _ (by omega)] at num;omega
      rw [ih (by omega) (by omega),if_neg neq,List.append_nil]

theorem row_cost (label:List Bool) (s:List Bool):(stamp label s).length=s.length*(label.length+1):=by
  induction s with
  | nil=>simp [stamp]
  | cons a s ih=>simp only [stamp,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
                 rw [ih,Nat.succ_mul];omega

theorem cost (B n:ℕ) (f:ℕ→List Bool) (M:ℕ) (fit:∀j<n,(f j).length≤M):
    (book (frames B n f)).length≤n*(M*(B+1)):=by
  induction n with
  | zero=>simp [frames,book]
  | succ n ih=>
    have last_:=Nat.mul_le_mul_right (B+1) (fit n (by omega));have prev:=ih (fun j hj=>fit j (by omega))
    simp only [frames,List.range_succ,List.map_append,List.map_singleton,book,List.flatMap_append,List.flatMap_singleton,List.length_append]
    change (book (frames B n f)).length+(stamp (List.ofFn (digits B n)) (f n)).length≤_
    rw [row_cost,List.length_ofFn,Nat.succ_mul];exact Nat.add_le_add prev last_

structure Live where
  query:NativeDfsLeaf.OwnerFile.Query
  depth:ℕ
  payload:ℕ→List Bool
  archive:query.g.archive=book (frames query.w depth payload)
  lt_:(query.g.origin query.i.val).1<depth
  fits:depth≤2^query.w

def Live.file (a:Live):List Bool:=a.query.source
def Live.selected (a:Live):List Bool:=pair (a.payload (a.query.g.origin a.query.i.val).1) (pair a.query.idBits a.query.ports)

theorem retrieved:Prints Live.file Live.selected:=by
  have z:=NativeDfsLeaf.OwnerFile.separated.reindex Live.query
  have args:=z.second.first.both z.first
  let fs:=fun a:Live=>frames a.query.w a.depth a.payload
  let keys:=fun a:Live=>digits a.query.w (a.query.g.origin a.query.i.val).1
  have req:Prints Live.file (fun a=>pair (List.ofFn (keys a)) (book (fs a))):=by
    apply args.congr;intro a;change pair a.query.depthBits a.query.g.archive=pair (List.ofFn (keys a)) (book (frames a.query.w a.depth a.payload));rw [←a.archive];rfl
  have result:Prints Live.file (fun a=>a.payload (a.query.g.origin a.query.i.val).1):=
    (req.then_ (read_book (fun a:Live=>a.query.w) keys fs)).congr (fun a=>slot _ _ _ _ a.lt_ a.fits)
  exact result.both z.second.second
end Paper7.NativeDfsControl.Archive
#print axioms Paper7.NativeDfsControl.Archive.retrieved
