# Web UI library

`web/html` and `web/app` build a [web page](web.md) from three things: a state, a `view` that turns the state into a page, and an `update` that turns the state and a message into the next state. Messages are values of your own type, so `match` makes you handle every one.

It is a library, not part of the language. A program names it in [`library.paths`](modules.md#libraries):

```
../../libraries
```

The library is young.

## A todo list

```typescript
pure module todo exports Todos, Msg, Drafted, Added, Removed, start, update, view;

import Html, html from pure module web/html;
import map, filter from pure module standard/list;

type Todo: { number: integer, title: string };
type Todos: { draft: string, next: integer, todos: List<Todo> };
type Msg = Drafted(string) | Added | Removed(integer);

start: Todos
start = { draft: "", next: 1, todos: [] };

update: (Todos, Msg) => Todos
update = (state, message) => match message {
  Drafted(words) then { ...state, draft: words }
  Added then added(state)
  Removed(number) then { ...state, todos: filter(state.todos, (todo) => todo.number != number) }
};

added: (Todos) => Todos
added = (state) => {
  if (state.draft == "") { return state; }
  todo = { number: state.next, title: state.draft };
  return { draft: "", next: state.next + 1, todos: [...state.todos, todo] };
};

view: (Todos) => Html<Msg>
view = (state) => html`
  <main>
    <form onSubmit={Added}>
      <input placeholder="What needs doing?" value={state.draft} onInput={(words) => Drafted(words)} />
      <button>Add</button>
    </form>
    <ul>{...map(state.todos, row)}</ul>
  </main>`;

row: (Todo) => Html<Msg>
row = (todo) => html`<li key={`${todo.number}`}>${todo.title} <button onClick={Removed(todo.number)}>Remove</button></li>`;
```

```typescript
shell module main exports main;

import Page from shell module standard/browser;
import run from shell module web/app;
import start, update, view from pure module todo;

main: () => void uses Page
main = () => { run(start, view, update); };
```

`view` and `update` are pure, so a test can call them with plain values. `run` uses only the `Page` effect, so a test can also handle that and drive the whole app with events of its own.

## Requests

An app that fetches or keeps things uses `runWithRequests`. Its `update` gives a `Next`: the new state, and a list of requests as plain data, from `web/request`. It also takes a first `Next`, for what to ask at the start.

| Request | What it does |
| --- | --- |
| `Get(address, make)` | Fetches the address, and later sends `make(reply)`. The reply is `None` if it failed. |
| `Keep(name, text)` | Keeps text in the browser. Read it back with `Page.kept(name)`. |
| `Go(address)` | Changes the address, as following a link would |

A reply can arrive after it has stopped mattering, so put into the message what it answers:

```
Typed(term) then {
  state: { ...state, waiting: term },
  requests: [Get("books.json", (reply) => Found(term, reply))]
}
Found(asked, reply) then if (asked != state.waiting) then ... // an old reply
```

[`examples/books`](https://github.com/scootfoundation/trellis-lang/tree/main/examples/books) is a whole app built this way.

## Addresses

An app whose pages can be linked to uses `runWithAddresses`. It is `runWithRequests` with one more argument, which makes a message from an address. The message is sent for the address the app opens at, and again each time it changes, whether by a link, the back button or `Go`.

An address is what comes after the `#` in the browser's, so any server can serve every one of them. A link to one is an ordinary link:

```typescript
pure module site exports Page, Home, Book, NotFound, Msg, Opened, start, update, view;

import Html, html from pure module web/html;
import Next from pure module web/request;

type Page = Home | Book(string) | NotFound;
type Msg = Opened(string);

start: Next<Page, Msg>
start = { state: Home, requests: [] };

update: (Page, Msg) => Next<Page, Msg>
update = (page, message) => match message {
  Opened(address) then { state: pageAt(address), requests: [] }
};

view: (Page) => Html<Msg>
view = (page) => html`
  <main>
    <nav><a href="#">Home</a> <a href="#emma">Emma</a></nav>
    ${title(page)}
  </main>`;

pageAt: (string) => Page
pageAt = (address) => {
  if (address == "") { return Home; }
  if (address == "emma") { return Book("Emma"); }
  return NotFound;
};

title: (Page) => string
title = (page) => match page {
  Home then "Choose a book"
  Book(name) then name
  NotFound then "Nothing here"
};
```

```typescript
shell module main exports main;

import Page from shell module standard/browser;
import runWithAddresses from shell module web/app;
import start, update, view, Opened from pure module site;

main: () => void uses Page
main = () => { runWithAddresses(start, Opened, view, update); };
```

## Elements and attributes

The page is written in [html blocks](basics.md#html-blocks), which call the functions below. They can be called directly too: `<p class="note">Hi</p>` is `p([class("note")], [text("Hi")])`.

There is a function for each element, so a misspelled tag does not compile. Each takes its attributes and then its children: `main`, `section`, `header`, `footer`, `nav`, `form`, `label`, `div`, `p`, `h1`, `h2`, `h3`, `ul`, `ol`, `li`, `span`, `button` and `a`. `input` takes only attributes. `text(words)` shows words, escaped.

| Attribute | What it does |
| --- | --- |
| `key(name)` | Tells the items of a list apart. See [Lists](#lists). |
| `class(names)`, `id(name)` | For styles and links |
| `placeholder(words)`, `value(words)` | What an input shows |
| `typeAttribute(name)` | The `type` of an input |
| `disabled(isOn)`, `checked(isOn)` | On when given `true` |
| `href(address)` | Left out unless the address is on this site, or starts `http:`, `https:` or `mailto:` |
| `onClick(message)` | Sends the message when clicked |
| `onInput(make)` | After each change, sends `make(words)` for what is in the box |
| `onSubmit(message)` | On a `form`, sends the message when it is submitted, as by pressing Enter in one of its boxes. No page is loaded. |
| `onKey(make)` | Sends `make(name)` for a key that types nothing, such as `"Enter"`, `"Escape"` or `"ArrowUp"`, pressed in the element or one inside it |
| `onCheck(make)` | On a checkbox, sends `make(isOn)` when it is ticked or cleared |

A form with a box and a button needs no message for each way of sending it:

```
<form onSubmit={Added}>
  <input value={state.draft} onInput={(words) => Drafted(words)} />
  <button>Add</button>
</form>
```

## Lists

When the page changes, an element is kept and altered where it can be, so that what someone is typing in it is not lost. Without a key, elements are matched by their place, so removing the first item of a list gives its element to the second. Give each item a `key` that stays with it, and each keeps its own element, along with its focus and anything typed there.

```
row = (todo) => html`<li key={`${todo.number}`}>...</li>`;
```

## Components

A component is a state type, a message type, and the functions that change and show it. The page that holds one keeps its state, and uses `wrap` to turn its messages into messages of its own:

```
type Msg = Counted(CounterMsg) | ...

view = (state) => html`
  <main>{wrap(counterView(state.counter), (message) => Counted(message))}</main>`;

update = (state, message) => match message {
  Counted(inner) then { ...state, counter: counterUpdate(state.counter, inner) }
  ...
};
```

[`examples/counter`](https://github.com/scootfoundation/trellis-lang/tree/main/examples/counter) holds a component on its own.
