 (* ==========================================================================
   INPF12 - Projet 2025-2026
   Système de vérification de normalisation de base de données
   ========================================================================== *)

(* Le type [dbtype] défini les différents types possiblement présents
   en base dans notre cadre.

  Nous n'aurons ici besoin que de deux types primitifs.

  - les entiers représentés ici par TInt
  - les textes représentés ici par TText
 *)
type dbtype =
  | TInt  (* type des entrées entières *)
  | TText (* type des entrées textes   *)
;;

(* Le type [coltype] est le type représentant un champ dans une table
   de notre système.

   Il est composé d'un couple comprenant le type des valeurs présentes
   dans ce champ d'une part et d'un booléen exprimant la possibilité
   (dans le cas où le booléen est à [true]) ou non pour ce champs
   d'adopter la valeur [NULL] *)
type coltype = dbtype * bool ;;

(* Le type [dbvalue] est le type des *VALEURS* présentes en base.

  Nous aurons besoin ici de trois types de valeurs.

  - les valeurs entières munies de leurs valeurs
  - les valeurs textuelles munies de leurs valeurs
  - la valeur null qui pourras être indifféremment considérée de type
   [TInt] et [TText].  *)
type dbvalue =
  | VInt of int     (* valeurs entières   *)
  | VText of string (* valeurs textuelles *)
  | VNull           (* la valeur NULL *)
;;

(* Le schéma d'une table est une liste de couple dont le premier
   élément est le nom du champs et le second est le type du champs de
   type [coltype] *)
type schema = (string * coltype) list ;;

(* Une ligne d'une table est une liste de valeurs.
 *)
type row = dbvalue list ;;

(* Une [table] est la donnée d'un schéma et d'une liste de lignes *)
type table = { cols : schema; rows : row list } ;;

(* Le type [fd] représente le type des dépendances fonctionnelles
   d'une table.

   Il est composé d'un couple (lhs,rhs) dont chacun des deux membres
   est une liste de nom de champs.

   La dépendance (lhs,rhs) représente bien évidement la dépendance lhs -> rhs. 
 *)
type fd = (string list) * (string list) ;;


(* ==========================================================================
   Exceptions utilisées dans ce projet
   ========================================================================== *)

(* Levée lorsqu'un schéma est invalide (colonnes en double, liste vide...) *)
exception Invalid_schema of string

(* Levée lorsqu'une ligne ne correspond pas au schéma de la table *)
exception Invalid_row of string

(* Levée lorsqu'un champ demandé n'existe pas dans la table *)
exception Unknown_field of string

(* Levée lors d'un produit cartésien entre tables ayant des colonnes en commun *)
exception Conflicting_columns of string


(* ==========================================================================
   Fonctions utilitaires internes
   ========================================================================== *)

(* [column_names s] retourne la liste des noms de colonnes d'un schéma [s].
   @requires s est une liste de paires (nom, type)
   @requires fst est une fonction qui prend en 
   argument un couple et qui renvoie le premier element
   @ensures  retourne la liste des noms de colonnes *)
let column_names = fun s ->
  List.map fst s

(* [has_duplicates lst] teste si une liste de chaînes contient des doublons.
   @requires lst est une liste de chaînes de caractères
   @ensures  retourne true ssi lst contient au moins un doublon *)
let has_duplicates = fun lst ->
  let sorted = List.sort String.compare lst in
  let rec aux = fun l -> match l with
    | [] | [_] -> false
    | a :: b :: rest -> a = b || aux (b :: rest)
  in
  aux sorted

(* [value_matches_type v (t, nullable)] vérifie qu'une valeur [v] est
   compatible avec le type de colonne [(t, nullable)].
   @requires v est une dbvalue, (t, nullable) est un coltype
   @ensures  retourne true ssi v est compatible avec le type *)
let value_matches_type = fun v -> fun (t, nullable) ->
  match v with
  | VNull   -> nullable
  | VInt _  -> t = TInt
  | VText _ -> t = TText

(* [index_of name schema] retourne l'index (commence à 0) de la colonne [name]
   dans le schéma [schema].
   @requires name est un nom de colonne, schema est un schéma valide
   @ensures  retourne Some i si la colonne est trouvée à l'index i, None sinon *)
let index_of = fun name -> fun s ->
  let rec aux = fun i -> fun l -> match l with
    | [] -> None
    | (n, _) :: rest -> if n = name then Some i else aux (i + 1) rest
  in
  aux 0 s

(* [get_value_at row i] retourne la valeur à l'index [i] dans la ligne [row].
   @requires 0 <= i < List.length row
   @ensures  retourne la valeur à la position i
   List.nth l i permet de renvoyer la valeur à la position i dans la liste l
   @raises   Invalid_row si l'index est hors bornes *)
let get_value_at = fun r -> fun i ->
  try List.nth r i
  with _ -> raise (Invalid_row "Index hors bornes dans la ligne") 

(* [subrow row indices] retourne la sous-ligne correspondant aux indices donnés.
   @requires indices est une liste d'indices valides pour row
   @ensures  retourne la liste des valeurs aux positions spécifiées *)
let subrow = fun r -> fun indices ->
  List.map (get_value_at r) indices

(* [fields_to_indices fields schema] convertit une liste de noms de champs
   en liste d'indices dans le schéma.
   @requires fields est une liste de noms de colonnes, schema est valide
   @ensures  retourne la liste des indices correspondants
   @raises   Unknown_field si un champ n'existe pas dans le schéma *)
let fields_to_indices = fun fields -> fun s ->
  List.map (fun name ->
    match index_of name s with
    | Some i -> i
    | None   -> raise (Unknown_field ("Champ inconnu : " ^ name))
  ) fields

(* [power_set lst] calcule l'ensemble des parties d'une liste.
   @requires lst est une liste quelconque
   @ensures  retourne la liste de toutes les sous-listes de lst,
             incluant la liste vide *)
let power_set = fun lst ->
  List.fold_left
    (fun acc x -> acc @ List.map (fun s -> x :: s) acc)
    [[]]
    lst

(* [list_diff a b] retourne les éléments de [a] absents de [b].
   @requires a et b sont des listes de chaînes
   @ensures  retourne { x in a | x not in b } *)
let list_diff = fun a -> fun b ->
  List.filter (fun x -> not (List.mem x b)) a

(* [list_subset a b] teste si [a] est un sous-ensemble de [b].
   @requires a et b sont des listes de chaînes
   List.for_all p l verifie que tous les elements de la liste l respectent
   le prédicat p
   @ensures  retourne true ssi tout élément de a est dans b *)
let list_subset = fun a -> fun b ->
  List.for_all (fun x -> List.mem x b) a

(* [lists_equal a b] teste l'égalité ensembliste de deux listes de chaînes.
   @requires a et b sont des listes de chaînes sans doublons
   @ensures  retourne true ssi a et b contiennent les mêmes éléments 
   (Preuve par double inclusion) *)
let lists_equal = fun a -> fun b ->
  list_subset a b && list_subset b a


(* ==========================================================================
   Partie 1 : Fonctions de base
   ========================================================================== *)

(* [check_table tbl] vérifie que la table [tbl] est valide.

   Type : table -> bool

   @requires tbl est une valeur de type table
   @ensures  retourne true si et seulement si :
             - le schéma contient au moins une colonne,
             - les noms de colonnes sont tous distincts,
             - chaque ligne a exactement autant de valeurs que de colonnes,
             - chaque valeur est compatible avec le type de sa colonne.
   @raises   Aucune exception : retourne false en cas d'invalidité. *)
let check_table = fun tbl ->
  let s = tbl.cols in
  (* Schéma non vide *)
  if s = [] then false
  else
    let names = column_names s in
    (* Noms de colonnes uniques *)
    if has_duplicates names then false
    else
      let n = List.length s in
      (* Vérification de chaque ligne *)
      List.for_all (fun r ->
        List.length r = n &&
        List.for_all2 (fun v (_, ct) -> value_matches_type v ct) r s
      ) tbl.rows
;;

(* [insert tbl r] insère la ligne [r] dans la table [tbl] si elle est valide.

   Type : table -> row -> table

   @requires tbl est une table valide au sens de check_table,
             r est une liste de dbvalue
   @ensures  retourne une nouvelle table identique à tbl avec la ligne r
             ajoutée à la fin de la liste des lignes.
   @raises   Invalid_row si r n'a pas la bonne longueur ou si une valeur
             n'est pas compatible avec le type de sa colonne. *)
let insert = fun tbl -> fun r ->
  let s = tbl.cols in
  let n = List.length s in
  if List.length r <> n then
    raise (Invalid_row
      (Printf.sprintf "La ligne a %d valeurs mais le schéma en attend %d"
         (List.length r) n))
  else if not (List.for_all2 (fun v (_, ct) -> value_matches_type v ct) r s) then
    raise (Invalid_row "Une valeur ne correspond pas au type de sa colonne")
  else
    { tbl with rows = tbl.rows @ [r] }
;;

(* [prod tbl1 tbl2] calcule le produit cartésien de [tbl1] et [tbl2].

   Type : table -> table -> table

   @requires tbl1 et tbl2 sont des tables valides au sens de check_table,
             et leurs schémas n'ont aucun nom de colonne en commun.
   @ensures  retourne une table dont le schéma est la concaténation des schémas
             de tbl1 et tbl2, et dont les lignes sont toutes les combinaisons
             possibles d'une ligne de tbl1 et d'une ligne de tbl2.
   @raises   Conflicting_columns si les deux tables ont des colonnes de même nom. *)
let prod = fun tbl1 -> fun tbl2 ->
  let names1 = column_names tbl1.cols in
  let names2 = column_names tbl2.cols in
  let common = List.filter (fun n -> List.mem n names2) names1 in
  if common <> [] then
    raise (Conflicting_columns
      ("Colonnes en conflit : " ^ String.concat ", " common))
  else
    let new_schema = tbl1.cols @ tbl2.cols in
    let new_rows =
      List.concat_map
        (fun r1 -> List.map (fun r2 -> r1 @ r2) tbl2.rows)
        tbl1.rows
    in
    { cols = new_schema; rows = new_rows }
;;

(* [projection tbl fields] projette la table [tbl] sur les champs [fields].

   Type : table -> string list -> table

   @requires tbl est une table valide au sens de check_table,
             fields est une liste non vide de noms de colonnes de tbl,
             sans doublons.
   @ensures  retourne une table dont le schéma contient exactement les colonnes
             nommées dans fields dans l'ordre de fields, et dont chaque ligne
             ne contient que les valeurs correspondant à ces colonnes.
   @raises   Unknown_field si un élément de fields n'est pas une colonne de tbl. *)
let projection = fun tbl -> fun fields ->
  let indices = fields_to_indices fields tbl.cols in
  let new_schema = List.map (fun i -> List.nth tbl.cols i) indices in
  let new_rows = List.map (fun r -> subrow r indices) tbl.rows in
  { cols = new_schema; rows = new_rows }
;;

(* [restrict tbl f] restreint la table [tbl] aux lignes satisfaisant [f].
   Type : table -> (row -> bool) -> table
   @requires tbl est une table valide au sens de check_table,
             f est une fonction totale de type row -> bool.
   @ensures  retourne une table de même schéma que tbl, dont les lignes sont
             exactement celles de tbl pour lesquelles f retourne true.
   @raises   Aucune exception propre ; les exceptions levées par f se propagent. *)
let restrict = fun tbl -> fun f ->
  { tbl with rows = List.filter f tbl.rows }
;;

(* --------------------------------------------------------------------------
   Fonctions auxiliaires de construction de prédicats de restriction
   -------------------------------------------------------------------------- *)

(* [make_eq_filter tbl field value] construit un filtre testant l'égalité
   d'une colonne à une valeur.

   Type : table -> string -> dbvalue -> (row -> bool)

   @requires tbl est une table valide, field est un nom de colonne de tbl
   @ensures  retourne une fonction f telle que f r = true ssi la valeur de
             la colonne field dans r est égale à value
   @raises   Unknown_field si field n'est pas une colonne de tbl *)
let make_eq_filter = fun tbl -> fun field -> fun value ->
  match index_of field tbl.cols with
  | None   -> raise (Unknown_field ("Champ inconnu : " ^ field))
  | Some i -> fun r -> get_value_at r i = value

(* [make_and_filter f g] compose deux filtres par conjonction.
   @requires f et g sont des fonctions row -> bool
   @ensures  retourne un filtre qui accepte r ssi f r && g r *)
let make_and_filter = fun f -> fun g ->
  fun r -> f r && g r

(* [make_or_filter f g] compose deux filtres par disjonction.
   @requires f et g sont des fonctions row -> bool
   @ensures  retourne un filtre qui accepte r ssi f r || g r *)
let make_or_filter = fun f -> fun g ->
  fun r -> f r || g r


(* ==========================================================================
   Partie 2 : Normalisation
   ========================================================================== *)

(* [rows_agree_on tbl r1 r2 lhs_idx] teste si deux lignes ont les mêmes
   valeurs sur les colonnes d'indices [lhs_idx].
   @requires r1 et r2 sont des lignes valides de tbl, lhs_idx des indices valides
   @ensures  retourne true ssi les sous-lignes de r1 et r2 aux indices lhs_idx
             sont égales *)
let rows_agree_on = fun r1 -> fun r2 -> fun idx ->
  subrow r1 idx = subrow r2 idx

(* [is_functional_dep tbl lhs_idx rhs_idx] teste si lhs -> rhs est une
   dépendance fonctionnelle vérifiée dans les données de [tbl].
   @requires lhs_idx et rhs_idx sont des listes d'indices valides pour tbl
   @ensures  retourne true ssi pour toutes paires de lignes r1, r2 de tbl,
             si r1 et r2 coïncident sur lhs, alors elles coïncident sur rhs *)
let is_functional_dep = fun tbl -> fun lhs_idx -> fun rhs_idx ->
  let rows = tbl.rows in
  let rec check = fun l -> match l with
    | [] -> true
    | r1 :: rest ->
      List.for_all (fun r2 ->
        not (rows_agree_on r1 r2 lhs_idx) ||
        rows_agree_on r1 r2 rhs_idx
      ) rest
      && check rest
  in
  check rows

(* [compute_deps tbl] retourne TOUTES les dépendances fonctionnelles
   trouvées en étudiant les données présentes dans [tbl].

   Type : table -> fd list

   @requires tbl est une table valide au sens de check_table
   @ensures  retourne la liste de toutes les dépendances fonctionnelles (lhs, rhs)
             telles que :
             - lhs et rhs sont des sous-ensembles non vides et disjoints des
               colonnes de tbl,
             - lhs -> rhs est vérifiée par toutes les lignes de tbl.
             Les dépendances triviales (où rhs ⊆ lhs) sont exclues.
   @raises   Aucune exception propre. *)
let compute_deps = fun tbl ->
  if not (check_table tbl) then []
  else begin
    let names  = column_names tbl.cols in
    let n      = List.length names in
    let all_i  = List.init n (fun i -> i) in
    (* Toutes les parties non vides *)
    let non_empty_subsets =
      List.filter (fun s -> s <> []) (power_set all_i)
    in
    let result = ref [] in
    List.iter (fun lhs_idx ->
      let lhs_names = List.map (fun i -> List.nth names i) lhs_idx in
      (* rhs = colonnes hors lhs *)
      let rhs_all = List.filter (fun i -> not (List.mem i lhs_idx)) all_i in
      (* Toutes les parties non vides de rhs_all *)
      let rhs_subsets =
        List.filter (fun s -> s <> []) (power_set rhs_all)
      in
      List.iter (fun rhs_idx ->
        if is_functional_dep tbl lhs_idx rhs_idx then begin
          let rhs_names = List.map (fun i -> List.nth names i) rhs_idx in
          result := (lhs_names, rhs_names) :: !result
        end
      ) rhs_subsets
    ) non_empty_subsets;
    !result
  end
;;

(* [is_strict_subset a b] teste si [a] est un sous-ensemble strict de [b].
   @requires a et b sont des listes sans doublons
   @ensures  retourne true ssi a ⊂ b (a ⊆ b et a ≠ b) *)
let is_strict_subset = fun a -> fun b ->
  list_subset a b && not (lists_equal a b)

(* [compute_elementary_deps tbl] retourne TOUTES les dépendances fonctionnelles
   élémentaires trouvées dans [tbl].

   Une dépendance fonctionnelle lhs -> rhs est élémentaire si :
     - elle est non triviale (rhs ⊄ lhs),
     - aucun sous-ensemble strict de lhs ne détermine fonctionnellement rhs.

   Type : table -> fd list

   @requires tbl est une table valide au sens de check_table
   @ensures  retourne la liste des dépendances fonctionnelles élémentaires,
             c'est-à-dire les dépendances dont le membre gauche est minimal
             (on ne peut supprimer aucun attribut de lhs sans perdre la DF).
   @raises   Aucune exception propre. *)
let compute_elementary_deps = fun tbl ->
  let all_deps = compute_deps tbl in
  List.filter (fun (lhs, rhs) ->
    (* Vérifie qu'aucun sous-ensemble strict de lhs ne détermine rhs *)
    let strict_subsets =
      List.filter (fun s -> is_strict_subset s lhs && s <> [])
        (power_set lhs)
    in
    not (List.exists (fun sub_lhs ->
      List.exists (fun (l, r) ->
        lists_equal l sub_lhs && list_subset rhs r
      ) all_deps
    ) strict_subsets)
  ) all_deps
;;

(* --------------------------------------------------------------------------
   Fonctions auxiliaires pour la détermination du niveau de normalisation
   -------------------------------------------------------------------------- *)

(* [find_candidate_keys tbl elem_deps] calcule les clés candidates d'une table.

   Une clé candidate est un ensemble minimal de colonnes lhs tel que
   lhs -> (toutes les colonnes de la table) est une DF élémentaire.

   @requires tbl est valide, elem_deps = compute_elementary_deps tbl
   @ensures  retourne la liste des clés candidates (ensembles minimaux) *)
let find_candidate_keys = fun tbl -> fun elem_deps ->
  let names = column_names tbl.cols in
  let n     = List.length names in
  let all_i = List.init n (fun i -> i) in
  (* Toutes parties non vides *)
  let subsets =
    List.filter (fun s -> s <> [])
      (power_set (List.map (fun i -> List.nth names i) all_i))
  in
  (* Une clé est un ensemble lhs tel que lhs détermine fonctionnellement
     toutes les autres colonnes (directement ou par transitivité).
     On utilise ici une clôture par les DF élémentaires. *)
  (* Calcul de la clôture d'un ensemble d'attributs *)
  let closure = fun attrs ->
    let result = ref attrs in
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter (fun (lhs, rhs) ->
        if list_subset lhs !result then begin
          let new_attrs = List.filter (fun a -> not (List.mem a !result)) rhs in
          if new_attrs <> [] then begin
            result := !result @ new_attrs;
            changed := true
          end
        end
      ) elem_deps
    done;
    !result
  in
  (* Candidats : lhs dont la clôture = tous les attributs *)
  let candidates =
    List.filter (fun lhs ->
      let cl = closure lhs in
      list_subset names cl
    ) subsets
  in
  (* Garder uniquement les minimaux *)
  List.filter (fun lhs ->
    not (List.exists (fun other ->
      is_strict_subset other lhs
    ) candidates)
  ) candidates

(* [is_prime_attribute attr candidate_keys] teste si [attr] est un attribut
   premier (appartient à au moins une clé candidate).
   @ensures  retourne true ssi attr ∈ ⋃ candidate_keys *)
let is_prime_attribute = fun attr -> fun ckeys ->
  List.exists (fun k -> List.mem attr k) ckeys

(* [normalization_level tbl] retourne le niveau de normalisation de [tbl].

   Type : table -> int

   Les niveaux sont définis comme suit :
   - 1NF : la table est valide (schéma relationnel plat, types corrects).
           Retourne 1.
   - 2NF : 1NF + aucune dépendance fonctionnelle élémentaire ne relie
           une partie stricte d'une clé candidate à un attribut non premier.
           Retourne 2.
   - 3NF : 2NF + toute dépendance fonctionnelle élémentaire X -> A est telle
           que X est une super-clé ou A est un attribut premier.
           Retourne 3.

   @requires tbl est une valeur de type table
   @ensures  retourne un entier entre 1 et 3 représentant le niveau de
             normalisation ; retourne 0 si la table n'est pas en 1NF
             (c'est-à-dire n'est pas valide).
   @raises   Aucune exception propre. *)
let normalization_level = fun tbl ->
  (* 0 si pas même en 1NF *)
  if not (check_table tbl) then 0
  else begin
    let elem_deps  = compute_elementary_deps tbl in
    let ckeys      = find_candidate_keys tbl elem_deps in
    let names      = column_names tbl.cols in

    (* Vérification 2NF :
       Pas de DF élémentaire d'une partie stricte d'une clé vers un attribut
       non premier. *)
    let is_2nf =
      List.for_all (fun (lhs, rhs) ->
        (* lhs est-il une partie stricte d'une clé candidate ? *)
        let lhs_is_partial_key =
          List.exists (fun k -> is_strict_subset lhs k) ckeys
        in
        if not lhs_is_partial_key then true
        else
          (* Tous les attributs du rhs doivent être premiers *)
          List.for_all (fun a -> is_prime_attribute a ckeys) rhs
      ) elem_deps
    in

    if not is_2nf then 1
    else begin
      (* Vérification 3NF :
         Pour toute DF élémentaire X -> A (avec A non premier) :
         X doit être une super-clé (sa clôture contient tous les attributs). *)
      let closure_contains_all = fun lhs ->
        (* Clôture par toutes les DF élémentaires *)
        let result = ref lhs in
        let changed = ref true in
        while !changed do
          changed := false;
          List.iter (fun (l, r) ->
            if list_subset l !result then begin
              let new_a = List.filter (fun a -> not (List.mem a !result)) r in
              if new_a <> [] then begin
                result := !result @ new_a;
                changed := true
              end
            end
          ) elem_deps
        done;
        list_subset names !result
      in
      let is_3nf =
        List.for_all (fun (lhs, rhs) ->
          let lhs_is_superkey = closure_contains_all lhs in
          if lhs_is_superkey then true
          else
            (* Tous les attributs du rhs doivent être premiers *)
            List.for_all (fun a -> is_prime_attribute a ckeys) rhs
        ) elem_deps
      in
      if is_3nf then 3 else 2
    end
  end
;;


(* ==========================================================================
   Tests
   ========================================================================== *)

let () =
  (* -- Table exemple 1 : étudiant simple (devrait être 3NF) -- *)
  let t1 = {
    cols = [
      ("id",      (TInt,  false));
      ("nom",     (TText, false));
      ("prenom",  (TText, true ));
    ];
    rows = [
      [VInt 1; VText "Dupont"; VText "Alice"];
      [VInt 2; VText "Martin"; VText "Bob"  ];
      [VInt 3; VText "Durand"; VText "Carol"];
    ]
  } in
  Printf.printf "=== Table 1 (étudiant simple) ===\n";
  Printf.printf "check_table : %b\n" (check_table t1);
  Printf.printf "niveau normalisation : %d\n\n" (normalization_level t1);

  (* -- Table exemple 2 : violation de 2NF --
     commande(id_commande, id_produit, qte, nom_produit)
     id_commande, id_produit -> qte  (clé complète)
     id_produit              -> nom_produit (partie de clé -> non-clé) *)
  let t2 = {
    cols = [
      ("id_cmd",      (TInt,  false));
      ("id_prod",     (TInt,  false));
      ("qte",         (TInt,  false));
      ("nom_produit", (TText, false));
    ];
    rows = [
      [VInt 1; VInt 10; VInt 2; VText "Stylo"  ];
      [VInt 1; VInt 11; VInt 1; VText "Cahier" ];
      [VInt 2; VInt 10; VInt 3; VText "Stylo"  ];
      [VInt 2; VInt 12; VInt 5; VText "Gomme"  ];
    ]
  } in
  Printf.printf "=== Table 2 (violation 2NF) ===\n";
  Printf.printf "check_table : %b\n" (check_table t2);
  Printf.printf "niveau normalisation : %d\n\n" (normalization_level t2);

  (* -- Test insert -- *)
  Printf.printf "=== Test insert ===\n";
  let t1' = insert t1 [VInt 4; VText "Leclerc"; VText "Denis"] in
  Printf.printf "Nb lignes après insert : %d\n\n" (List.length t1'.rows);

  (* -- Test projection -- *)
  Printf.printf "=== Test projection (id, nom) ===\n";
  let t1_proj = projection t1 ["id"; "nom"] in
  List.iter (fun r ->
    List.iter (fun v ->
      match v with
      | VInt i  -> Printf.printf "%d " i
      | VText s -> Printf.printf "%s " s
      | VNull   -> Printf.printf "NULL "
    ) r;
    print_newline ()
  ) t1_proj.rows;

  (* -- Test restrict -- *)
  Printf.printf "\n=== Test restrict (id = 2) ===\n";
  let f = make_eq_filter t1 "id" (VInt 2) in
  let t1_res = restrict t1 f in
  Printf.printf "Nb lignes après restrict : %d\n\n" (List.length t1_res.rows);

  (* -- Test produit cartésien -- *)
  Printf.printf "=== Test produit cartésien ===\n";
  let ta = { cols = [("a", (TInt, false))]; rows = [[VInt 1]; [VInt 2]] } in
  let tb = { cols = [("b", (TText, false))]; rows = [[VText "x"]; [VText "y"]] } in
  let tp = prod ta tb in
  Printf.printf "Nb lignes produit : %d (attendu 4)\n\n" (List.length tp.rows);

  (* -- Dépendances fonctionnelles élémentaires de t2 -- *)
  Printf.printf "=== DFs élémentaires de table 2 ===\n";
  let edeps = compute_elementary_deps t2 in
  List.iter (fun (lhs, rhs) ->
    Printf.printf "{%s} -> {%s}\n"
      (String.concat ", " lhs)
      (String.concat ", " rhs)
  ) edeps;
  print_newline ()
;;
