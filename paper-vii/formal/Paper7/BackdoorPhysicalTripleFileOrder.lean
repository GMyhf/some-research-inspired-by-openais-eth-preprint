import Paper7.BackdoorPhysicalMinimum

namespace Paper7.QuadraticVerifier.BackdoorCount.TripleFile
open Explicit CircuitLanguages
open scoped BigOperators

abbrev Record (n:ℕ):=Fin n × Fin n × Fin n
def line (q:Record n):Fin 3→Fin n:=![q.1,q.2.1,q.2.2]
def parts (q:Record n):Support n:=Finset.univ.image (line q)
def Usable (U:Support n) (q:Record n):Prop:=q.1<q.2.1 ∧ q.2.1<q.2.2 ∧ q.1∈U ∧ q.2.1∈U ∧ q.2.2∈U
instance (U:Support n) (q:Record n):Decidable (Usable U q):=inferInstanceAs (Decidable (_∧_∧_∧_∧_))

theorem order (U:Support n) (q:Record n) (ok:Usable U q):StrictMono (line q):=by
  apply Fin.strictMono_iff_lt_succ.mpr;intro i;fin_cases i
  · exact ok.1
  · exact ok.2.1

theorem subset (U:Support n) (q:Record n) (ok:Usable U q):parts q∈U.powersetCard 3:=by
  refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
  · intro i hi;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi;fin_cases j
    · exact ok.2.2.1
    · exact ok.2.2.2.1
    · exact ok.2.2.2.2
  · unfold parts;rw [Finset.card_image_of_injective _ (order U q ok).injective];simp

def ascending (T:Support n) (h:T.card=3):Record n:=
  let f:=T.orderEmbOfFin h;(f 0,f 1,f 2)
theorem asc_line (T:Support n) (h:T.card=3):line (ascending T h)=T.orderEmbOfFin h:=by funext i;fin_cases i <;>rfl
theorem asc_parts (T:Support n) (h:T.card=3):parts (ascending T h)=T:=by rw [parts,asc_line,Finset.image_orderEmbOfFin_univ]
theorem asc_usable (U T:Support n) (sub:T⊆U) (h:T.card=3):Usable U (ascending T h):=by
  let f:=T.orderEmbOfFin h
  exact ⟨f.strictMono (by decide : (0:Fin 3)<1),f.strictMono (by decide : (1:Fin 3)<2),
    sub (T.orderEmbOfFin_mem h 0),sub (T.orderEmbOfFin_mem h 1),sub (T.orderEmbOfFin_mem h 2)⟩

def choices (U:Support n):{q:Record n // Usable U q} ≃ ↥(U.powersetCard 3) where
  toFun q:=⟨parts q.val,subset U q.val q.property⟩
  invFun T:=let h:=Finset.mem_powersetCard.mp T.property;⟨ascending T.val h.2,asc_usable U T.val h.1 h.2⟩
  left_inv q:=by
    apply Subtype.ext
    let T:=parts q.val;let h:=(Finset.mem_powersetCard.mp (subset U q.val q.property)).2
    have f:=Finset.orderEmbOfFin_unique (s:=T) h (f:=line q.val) (fun i=>Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) (order U q.val q.property)
    exact congrArg (fun g:Fin 3→Fin n=>(g 0,g 1,g 2)) f.symm
  right_inv T:=Subtype.ext (asc_parts T.val _)

theorem cardinal (U:Support n):Fintype.card {q:Record n // Usable U q}=U.card.choose 3:=by
  rw [Fintype.card_congr (choices U),Fintype.card_coe,Finset.card_powersetCard]

def entries (U:Support n):List (Record n):=(List.finRange n).flatMap fun i=>(List.finRange n).flatMap fun j=>
  (List.finRange n).flatMap fun k=>if Usable U (i,j,k) then [(i,j,k)] else []
theorem membership (U:Support n) (q:Record n):q∈entries U ↔ Usable U q:=by
  constructor
  · intro present;obtain ⟨i,_,jstep⟩:=List.mem_flatMap.mp present;obtain ⟨j,_,kstep⟩:=List.mem_flatMap.mp jstep;obtain ⟨k,_,item⟩:=List.mem_flatMap.mp kstep
    by_cases ok:Usable U (i,j,k)
    · simp only [if_pos ok,List.mem_singleton] at item;exact item ▸ ok
    · simp only [if_neg ok,List.not_mem_nil] at item
  · intro ok;obtain ⟨i,j,k⟩:=q
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_flatMap.mpr ⟨k,List.mem_finRange _,by simp [ok]⟩⟩⟩

theorem flat_size (f:Fin n→List α):((List.finRange n).flatMap f).length=∑i,(f i).length:=by rw [List.length_flatMap,←List.ofFn_eq_map,Fin.sum_ofFn]
theorem entries_size (U:Support n):(entries U).length=U.card.choose 3:=by
  rw [←cardinal,Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (fun q:Fin n × Fin n=>ite (Usable U (_,q)) 1 0)]
  rw [entries,flat_size];apply Finset.sum_congr rfl;intro i _;rw [flat_size];apply Finset.sum_congr rfl;intro j _;rw [flat_size]
  apply Finset.sum_congr rfl;intro k _;by_cases ok:Usable U (i,j,k) <;> simp [ok]

def all (L:BackdoorCount.Input n r):List (Record n):=(occurrences L).flatMap (fun row=>entries row.2)
theorem billed (L:BackdoorCount.Input n r):(all L).length=((occurrences L).map (fun t=>t.2.card.choose 3)).sum:=by
  simp only [all,List.length_flatMap,entries_size]

theorem edge_set (L:BackdoorCount.Input n r):((all L).map parts).toFinset=Backdoor.triples (Backdoor.present (supports L)):=by
  ext T;change T∈((all L).map parts).toFinset ↔ T∈(Backdoor.present (supports L)).biUnion (fun U=>U.powersetCard 3)
  simp only [List.mem_toFinset,List.mem_map,all,List.mem_flatMap,Finset.mem_biUnion]
  constructor
  · rintro ⟨q,⟨⟨j,U⟩,row,hit⟩,rfl⟩
    have present:U∈Backdoor.present (supports L):=Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr ((occurs L j U).mp row)⟩
    exact ⟨U,present,subset U q ((membership U q).mp hit)⟩
  · rintro ⟨U,row,inc⟩;obtain ⟨j,_,loc⟩:=Finset.mem_biUnion.mp row
    have entry:U∈L j:=List.mem_toFinset.mp loc;have h:=Finset.mem_powersetCard.mp inc
    exact ⟨ascending T h.2,⟨(j,U),(occurs L j U).mpr entry,(membership U _).mpr (asc_usable U T h.1 h.2)⟩,asc_parts T h.2⟩

end Paper7.QuadraticVerifier.BackdoorCount.TripleFile
#print axioms Paper7.QuadraticVerifier.BackdoorCount.TripleFile.billed
#print axioms Paper7.QuadraticVerifier.BackdoorCount.TripleFile.edge_set

